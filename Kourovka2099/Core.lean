module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace Kourovka.«20.99»

open Pointwise

private theorem recover {G : Type*} [Group G] (H : Subgroup G)
    (u v : G ⧸ H)
    (h : (Quotient.out u)⁻¹ * Quotient.out v ∈ H) : u = v := by
  exact (Quotient.out_eq u).symm.trans
    ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq v))

theorem two_le_gcd_index_of_disjoint_cosets
    (G : Type*) [Group G] (H K : Subgroup G) (a b : G)
    (hH : H.FiniteIndex) (hK : K.FiniteIndex)
    (hdis : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    2 ≤ Nat.gcd H.index K.index := by
  classical
  letI := hH
  letI := hK
  let N : Subgroup G := H ⊓ K
  let f : (G ⧸ N) → (G ⧸ H) × (G ⧸ K) :=
    fun q => (↑(Quotient.out q), ↑(Quotient.out q))
  have hf : Function.Injective f := by
    intro u v huv
    apply recover N u v
    exact ⟨QuotientGroup.eq.mp (congrArg Prod.fst huv),
      QuotientGroup.eq.mp (congrArg Prod.snd huv)⟩
  letI : Finite (G ⧸ N) := Finite.of_injective f hf
  have hp : 0 < H.index := Nat.card_pos (α := G ⧸ H)
  have hg : 0 < Nat.gcd H.index K.index :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hp
  by_contra hn
  have hc : Nat.Coprime H.index K.index := by
    change Nat.gcd H.index K.index = 1
    omega
  have hd : H.index * K.index ∣ N.index :=
    hc.mul_dvd_of_dvd_of_dvd
      (Subgroup.index_dvd_of_le (show N ≤ H from inf_le_left))
      (Subgroup.index_dvd_of_le (show N ≤ K from inf_le_right))
  have hle : Nat.card ((G ⧸ H) × (G ⧸ K)) ≤ Nat.card (G ⧸ N) := by
    rw [Nat.card_prod]
    exact Nat.le_of_dvd (Nat.card_pos (α := G ⧸ N)) hd
  letI := Fintype.ofFinite (G ⧸ N)
  letI := Fintype.ofFinite ((G ⧸ H) × (G ⧸ K))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, le_antisymm (Fintype.card_le_of_injective f hf) hle⟩
  obtain ⟨q,hq⟩ := hb.2 ((a : G ⧸ H), (b : G ⧸ K))
  have ha : a⁻¹ * Quotient.out q ∈ H :=
    QuotientGroup.eq.mp (congrArg Prod.fst hq.symm)
  have hb' : b⁻¹ * Quotient.out q ∈ K :=
    QuotientGroup.eq.mp (congrArg Prod.snd hq.symm)
  exact Set.disjoint_left.mp hdis
    (show Quotient.out q ∈ a • (H : Set G) from
      ⟨_,ha,mul_inv_cancel_left _ _⟩)
    ⟨_,hb',mul_inv_cancel_left _ _⟩

theorem kourovka_20_99.variants.k_eq_two
    (G : Type) [Group G] (H : Fin 2 → Subgroup G) (a : Fin 2 → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ 2 ≤ Nat.gcd (H i).index (H j).index := by
  exact ⟨0,1,by decide,two_le_gcd_index_of_disjoint_cosets G _ _ _ _
    (hfin 0) (hfin 1) (hdis (by decide : (0 : Fin 2) ≠ 1))⟩

theorem sum_index_quot_le_of_disjoint_cosets
    (G : Type*) [Group G] {k : ℕ} (H : Fin k → Subgroup G) (a : Fin k → G)
    (N : Subgroup G) (hN : N.FiniteIndex) (hle : ∀ i, N ≤ H i)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    (∑ i : Fin k, N.index / (H i).index) ≤ N.index := by
  classical
  letI := hN
  let T (i : Fin k) := ↥(H i) ⧸ N.subgroupOf (H i)
  let r (i : Fin k) (q : T i) : H i := Quotient.out q
  let f : (Σ i, T i) → G ⧸ N :=
    fun z => ↑(a z.1 * (r z.1 z.2 : G))
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hm : (a i * (r i x : G))⁻¹ * (a j * (r j y : G)) ∈ N :=
      QuotientGroup.eq.mp h
    have hij : i = j := by
      by_contra hn
      refine Set.disjoint_left.mp (hdis hn)
        (show a j * (r j y : G) ∈ a i • (H i : Set G) from ?_) ?_
      · refine ⟨_,(H i).mul_mem (r i x).property (hle i hm),?_⟩
        change a i * ((r i x : G) *
          ((a i * (r i x : G))⁻¹ * (a j * (r j y : G)))) = _
        rw [← mul_assoc, mul_inv_cancel_left]
      · exact ⟨_,(r j y).property,rfl⟩
    subst j
    have he : x = y := by
      apply recover (N.subgroupOf (H i))
      change (r i x : G)⁻¹ * (r i y : G) ∈ N
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hm
    rw [he]
  letI : Finite (Σ i, T i) := Finite.of_injective f hf
  letI : ∀ i, Finite (T i) := fun i =>
    Finite.of_injective (Sigma.mk i : T i → Σ j, T j)
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  letI : ∀ i, Fintype (T i) := fun i => Fintype.ofFinite (T i)
  letI := Fintype.ofFinite (G ⧸ N)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hc
  have he (i : Fin k) : N.index / (H i).index = Fintype.card (T i) := by
    rw [← Nat.card_eq_fintype_card]
    change N.index / (H i).index = N.relIndex (H i)
    have hp : 0 < (H i).index :=
      Nat.pos_of_dvd_of_pos (Subgroup.index_dvd_of_le (hle i))
        (Nat.card_pos (α := G ⧸ N))
    rw [← Subgroup.relIndex_mul_index (hle i), Nat.mul_div_cancel _ hp]
  simp_rw [he]
  change _ ≤ Nat.card (G ⧸ N)
  rw [Nat.card_eq_fintype_card]
  exact hc

private theorem large_pair (G : Type) [Group G] (k : ℕ) (hk : 1 < k)
    (H : Fin k → Subgroup G) (a : Fin k → G) (hf : ∀ i, (H i).FiniteIndex)
    (hd : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ min (H i).index (H j).index := by
  classical
  letI : ∀ i, (H i).FiniteIndex := hf
  let N : Subgroup G := ⨅ i, H i
  have hle (i : Fin k) : N ≤ H i := iInf_le H i
  let f : (G ⧸ N) → ∀ i, G ⧸ H i :=
    fun q _ => ↑(Quotient.out q)
  have hinj : Function.Injective f := by
    intro x y h
    apply recover N x y
    exact Subgroup.mem_iInf.mpr (fun i => QuotientGroup.eq.mp (congrFun h i))
  letI : Finite (G ⧸ N) := Finite.of_injective f hinj
  have hn : 0 < N.index := Nat.card_pos (α := G ⧸ N)
  have hN : N.FiniteIndex := ⟨hn.ne'⟩
  let q (i : Fin k) := N.index / (H i).index
  have hm (i : Fin k) : q i * (H i).index = N.index :=
    Nat.div_mul_cancel (Subgroup.index_dvd_of_le (hle i))
  have hs : (∑ i, q i) ≤ N.index :=
    sum_index_quot_le_of_disjoint_cosets G H a N hN hle hd
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin k => (H i).index)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  let s := Finset.univ.erase i
  have hcard : s.card = k - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
  have hqi : q i ≠ 0 := by
    intro hz
    have h := hm i
    rw [hz,zero_mul] at h
    exact hn.ne h
  rw [← Finset.add_sum_erase _ _ hi] at hs
  have hlt : (∑ j ∈ s, q j) < N.index := by
    change q i + (∑ j ∈ s, q j) ≤ N.index at hs
    omega
  by_contra hno
  have hb (j : Fin k) (hj : j ∈ s) : (H j).index ≤ k - 1 := by
    have hji := (Finset.mem_erase.mp hj).1
    have hmax' := hmax j (Finset.mem_univ j)
    by_contra h
    have hkj : k ≤ (H j).index := by omega
    have hki := hkj.trans hmax'
    rcases lt_or_gt_of_ne hji with h' | h'
    · exact hno ⟨j,i,h',le_min hkj hki⟩
    · exact hno ⟨i,j,h',le_min hki hkj⟩
  have hc : s.card * N.index ≤ (∑ j ∈ s, q j) * (k - 1) := by
    calc
      _ = ∑ _j ∈ s, N.index := by simp
      _ ≤ ∑ j ∈ s, q j * (k - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hm j).symm.le.trans (Nat.mul_le_mul_left _ (hb j hj))
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hcard,Nat.mul_comm (k - 1)] at hc
  exact (Nat.not_le_of_lt
    (Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < k - 1))) hc

theorem kourovka_20_99.variants.equal_index
    (G : Type) [Group G] (k : ℕ) (hk : 1 < k) (H : Fin k → Subgroup G) (a : Fin k → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (heq : ∀ i j, (H i).index = (H j).index)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  obtain ⟨i,j,h,hk'⟩ := large_pair G k hk H a hfin hdis
  exact ⟨i,j,h,hk'.trans (by rw [heq i j, Nat.gcd_self, min_self])⟩

theorem kourovka_20_99.variants.prime_power_indices
    (G : Type) [Group G] (k p : ℕ) (hk : 1 < k) (hp : p.Prime)
    (H : Fin k → Subgroup G) (a : Fin k → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (hpp : ∀ i, ∃ e : ℕ, (H i).index = p ^ e)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  obtain ⟨i,j,h,hk'⟩ := large_pair G k hk H a hfin hdis
  obtain ⟨u,hu⟩ := hpp i
  obtain ⟨v,hv⟩ := hpp j
  refine ⟨i,j,h,hk'.trans ?_⟩
  rw [hu,hv]
  rcases le_total u v with huv | hvu
  · rw [Nat.gcd_eq_left (pow_dvd_pow p huv)]
    exact min_le_left _ _
  · rw [Nat.gcd_eq_right (pow_dvd_pow p hvu)]
    exact min_le_right _ _

theorem kourovka_20_99.variants.isPGroup
    (G : Type) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hG : IsPGroup p G)
    (k : ℕ) (hk : 1 < k) (H : Fin k → Subgroup G) (a : Fin k → G)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  refine kourovka_20_99.variants.prime_power_indices G k p hk hp H a
    (fun _ => inferInstance) ?_ hdis
  intro i
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hG
  have hd : (H i).index ∣ p ^ n := by
    rw [← hn]
    exact ⟨Nat.card (H i), (H i).index_mul_card.symm⟩
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp).mp hd
  exact ⟨m,hm⟩

@[ext] structure Trip (m n : ℕ) where
  i : Fin m
  b : Fin n
  w : Fin m
  deriving DecidableEq

instance (m n : ℕ) : Finite (Trip m n) :=
  Finite.of_injective (fun t : Trip m n => (t.i,t.b,t.w))
    (by rintro ⟨i,b,w⟩ ⟨j,c,v⟩ h; simpa using h)

def tripEquiv (m n : ℕ) : Trip m n ≃ Fin m × Fin n × Fin m where
  toFun t := (t.i,t.b,t.w)
  invFun t := ⟨t.1,t.2.1,t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def model {m n : ℕ} [NeZero m] [NeZero n]
    (f : Fin m → Fin n → Fin n → Fin n) (r : Fin m → Fin n → Fin n)
    (A : ∀ i j b c d, f (i+j) (f i b c) d = f i b (f j c d))
    (L : ∀ b, f 0 0 b = b) (R : ∀ i b, f i b 0 = b)
    (I : ∀ i b, f (-i) (r i b) b = 0) : Group (Trip m n) where
  mul x y := ⟨x.i+y.i,f x.i x.b y.b,x.w+y.w⟩
  one := ⟨0,0,0⟩
  inv x := ⟨-x.i,r x.i x.b,-x.w⟩
  mul_assoc x y z :=
    Trip.ext (add_assoc x.i y.i z.i) (A x.i y.i x.b y.b z.b)
      (add_assoc x.w y.w z.w)
  one_mul x := Trip.ext (zero_add x.i) (L x.b) (zero_add x.w)
  mul_one x := Trip.ext (add_zero x.i) (R x.i x.b) (add_zero x.w)
  inv_mul_cancel x := Trip.ext (neg_add_cancel x.i) (I x.i x.b) (neg_add_cancel x.w)

abbrev X := Trip 3 4
abbrev Y := Trip 2 3

def rot (i : Fin 3) (b : Fin 4) : Fin 4 :=
  if b = 0 then 0 else ⟨1 + (b.val + i.val + 2) % 3, by omega⟩

def mix (i : Fin 3) (b c : Fin 4) : Fin 4 :=
  ⟨(b.val ^^^ (rot i c).val) % 4, by omega⟩

set_option maxHeartbeats 1200000 in
instance : Group X := model mix (fun i b => rot (-i) b)
  (by decide) (by decide) (by decide) (by decide)

instance : Group Y := model (m := 2) (n := 3)
  (fun i b c => b + (if i = 0 then c else -c))
  (fun i b => if i = 0 then -b else b)
  (by decide) (by decide) (by decide) (by decide)

def x (i b w : ℕ) : X :=
  ⟨⟨i%3,by omega⟩,⟨b%4,by omega⟩,⟨w%3,by omega⟩⟩

def L (n : ℕ) : List X :=
  if n < 2 then (List.range 3).map (x (n+1) 0) else
  let a := (n-2)/3
  let b := (n-2)%3
  let u := if a = b then a else (a+3-b)%3
  let v := if a = 0 then b else (a+3-b)%3
  [x 0 ((a+1) ^^^ (b+1)) u,x 1 (1+(a+2)%3) v,x 2 (1+(b+1)%3) (6-u-v)]

def F (n : ℕ) : List X :=
  (List.range 6).map fun t => x (n/2) (2*(n%2)+t/3) (t%3)

def P : ℕ → List Y
  | 0 => [⟨0,0,1⟩,⟨1,0,1⟩]
  | 1 => [⟨0,1,1⟩,⟨0,1,0⟩]
  | 2 => [⟨0,2,1⟩,⟨1,1,0⟩]
  | 3 => [⟨0,0,0⟩,⟨1,0,0⟩]
  | _ => [⟨0,2,0⟩,⟨1,2,0⟩]

def U : List Y := [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,2,0⟩,⟨1,0,0⟩,⟨1,1,0⟩,⟨1,2,0⟩]
def B : List Y := [⟨0,0,1⟩,⟨0,1,1⟩,⟨0,2,1⟩]

def row (i : Fin 73) : List X × List Y :=
  let n := i.val
  let d := [x 0 1 0,x 0 2 0]
  if n = 0 then (d,[⟨1,0,1⟩])
  else if n = 1 then ([x 0 3 0],B)
  else if n < 57 then (L ((n-2)/5),P ((n-2)%5))
  else if n = 57 then (d,B)
  else if n < 61 then ([x 0 (n-57) 0],U)
  else (F ((n-61)/2),[⟨1,if n%2 = 1 then 1 else 2,1⟩])

def loc {α : Type} [DecidableEq α] (s : ℕ → List α) (m : ℕ) (z : α) : ℕ :=
  ((List.range m).find? (fun j => decide (z ∈ s j))).getD m

def owner (a : X) (b : Y) : ℕ :=
  if b.w = 1 ∧ b.i = 1 ∧ b.b ≠ 0 then 61 + 2*(2*a.i.val+a.b.val/2)+(b.b.val-1)
  else if a.i = 0 ∧ a.w = 0 ∧ a.b ≠ 0 then
    if b.w = 0 then 57+a.b.val
    else if b.i = 0 then (if a.b.val = 3 then 1 else 57) else 0
  else 2 + 5*loc L 11 a + loc P 5 b

def Tile {G : Type} [Group G] [DecidableEq G] (s : List G) : Prop :=
  s.headD 1 ∈ s ∧ s.Nodup ∧
    (s.all fun b => s.all fun c => decide (s.headD 1 * b⁻¹ * c ∈ s)) = true

def quota (i : Fin 73) : ℕ :=
  if i.val = 0 then 216 else if i.val = 1 then 144 else 72

private theorem cardList {α : Type} [DecidableEq α] (s : List α) (h : s.Nodup) :
    Nat.card {z // z ∈ s} = s.length := by
  let e : {z // z ∈ s} ≃ ↥s.toFinset :=
    { toFun := fun z => ⟨z.1,List.mem_toFinset.mpr z.2⟩
      invFun := fun z => ⟨z.1,List.mem_toFinset.mp z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup h]

private theorem rectangle (u : List X) (v : List Y) (hu : Tile u) (hv : Tile v) :
    ∃ (H : Subgroup (X × Y)) (a : X × Y), H.index = 432 / (u.length * v.length) ∧
      a • (H : Set (X × Y)) = {z : X × Y | z.1 ∈ u ∧ z.2 ∈ v} := by
  let a : X × Y := (u.headD 1,v.headD 1)
  let S : Set (X × Y) := {z | z.1 ∈ u ∧ z.2 ∈ v}
  have ha : a ∈ S := ⟨hu.1,hv.1⟩
  have hx := hu.2.2
  have hy := hv.2.2
  simp only [List.all_eq_true, decide_eq_true_eq] at hx hy
  have hc (b c : X × Y) (hb : b ∈ S) (hc' : c ∈ S) :
      a * b⁻¹ * c ∈ S :=
    ⟨hx _ hb.1 _ hc'.1,hy _ hb.2 _ hc'.2⟩
  have ho : a * 1 ∈ S := by simpa using ha
  have hs (b c : X × Y) (hb : a * b ∈ S) (hc' : a * c ∈ S) :
      a * (b⁻¹ * c) ∈ S := by
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using
      hc (a*b) (a*c) hb hc'
  have hi (b : X × Y) (hb : a * b ∈ S) : a * b⁻¹ ∈ S := by
    simpa only [mul_one] using hs b 1 hb ho
  let H : Subgroup (X × Y) :=
    { carrier := {z | a * z ∈ S}
      one_mem' := ho
      inv_mem' := fun {b} hb => hi b hb
      mul_mem' := fun {b c} hb hc' => by
        change a * (b * c) ∈ S
        simpa only [inv_inv] using hs b⁻¹ c (hi b hb) hc' }
  have he : a • (H : Set (X × Y)) = S := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb
    · intro hz
      refine ⟨a⁻¹ * z,?_,mul_inv_cancel_left _ _⟩
      change a * (a⁻¹ * z) ∈ S
      rwa [mul_inv_cancel_left]
  let e : ↥H ≃ ↥S :=
    { toFun := fun z => ⟨a * z.1,z.2⟩
      invFun := fun z => ⟨a⁻¹ * z.1,by
        change a * (a⁻¹ * z.1) ∈ S
        rw [mul_inv_cancel_left]
        exact z.2⟩
      left_inv := fun z => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun z => Subtype.ext (mul_inv_cancel_left _ _) }
  let e' : ↥S ≃ {z // z ∈ u} × {z // z ∈ v} :=
    { toFun := fun z => (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
      invFun := fun z => ⟨(z.1.1,z.2.1),z.1.2,z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card H = u.length * v.length := by
    rw [Nat.card_congr e, Nat.card_congr e', Nat.card_prod,
      cardList u hu.2.1, cardList v hv.2.1]
  have hg : Nat.card (X × Y) = 432 := by
    rw [Nat.card_prod, Nat.card_congr (tripEquiv 3 4),
      Nat.card_congr (tripEquiv 2 3)]
    simp [Nat.card_eq_fintype_card]
  have hq : H.index * (u.length * v.length) = 432 := by
    rw [← hcard,H.index_mul_card,hg]
  have hp : 0 < u.length * v.length := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hq
    contradiction
  refine ⟨H,a,?_,he⟩
  rw [← hq,Nat.mul_div_cancel _ hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem certificate (i : Fin 73) : Tile (row i).1 ∧ Tile (row i).2 ∧
    432 / ((row i).1.length * (row i).2.length) = quota i := by
  revert i
  unfold Tile
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem ownership (i : Fin 73) :
    ∀ a ∈ (row i).1, ∀ b ∈ (row i).2, owner a b = i.val := by
  have ht : ∀ j : Fin 73, ((row j).1.all fun a =>
      (row j).2.all fun b => decide (owner a b = j.val)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ht i

private theorem gap {i j : Fin 73} (h : i < j) : Nat.gcd (quota i) (quota j) < 73 := by
  have hij : i.val < j.val := h
  unfold quota
  split_ifs <;> first | decide | omega

theorem kourovka_20_99_disproved :
    ¬ (∀ (G : Type) (_ : Group G) (k : ℕ), 1 < k → ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
      (∀ i, (H i).FiniteIndex) →
      (Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
        ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index) := by
  intro sun
  have hs : ∀ i : Fin 73, ∃ (H : Subgroup (X × Y)) (a : X × Y), H.index = quota i ∧
      a • (H : Set (X × Y)) = {z : X × Y | z.1 ∈ (row i).1 ∧ z.2 ∈ (row i).2} := by
    intro i
    obtain ⟨hu,hv,hm⟩ := certificate i
    rw [← hm]
    exact rectangle _ _ hu hv
  choose H a he using hs
  have hd : Pairwise fun i j =>
      Disjoint (a i • (H i : Set (X × Y))) (a j • (H j : Set (X × Y))) := by
    intro i j hij
    rw [(he i).2,(he j).2,Set.disjoint_left]
    intro z hi hj
    exact hij (Fin.ext ((ownership i _ hi.1 _ hi.2).symm.trans
      (ownership j _ hj.1 _ hj.2)))
  obtain ⟨i,j,hij,hg⟩ :=
    sun (X × Y) inferInstance 73 (by decide) H a (fun _ => inferInstance) hd
  rw [(he i).1,(he j).1] at hg
  exact (Nat.not_lt_of_ge hg) (gap hij)

end Kourovka.«20.99»
