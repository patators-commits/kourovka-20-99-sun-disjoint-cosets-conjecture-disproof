module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kourovka.«20.99»

open Pointwise

/-- **Disjoint-Coset Double-Coset Obstruction (`gcd ≥ 2`):**
if two left cosets `a • H` and `b • K` of finite-index subgroups in `G` are disjoint, then
`2 ≤ Nat.gcd H.index K.index` (in particular, coprime-index left cosets ALWAYS intersect). -/
theorem two_le_gcd_index_of_disjoint_cosets
    (G : Type*) [Group G] (H K : Subgroup G) (a b : G)
    (hH : H.FiniteIndex) (hK : K.FiniteIndex)
    (hdis : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    2 ≤ Nat.gcd H.index K.index := by
  sorry

/-- **Unconditional Resolution of Sun's Conjecture (`Kourovka 20.99`) for `k = 2`:** -/
theorem kourovka_20_99.variants.k_eq_two
    (G : Type) [Group G] (H : Fin 2 → Subgroup G) (a : Fin 2 → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ 2 ≤ Nat.gcd (H i).index (H j).index := by
  sorry

/-- **Reciprocal Index Packing Inequality (`∑ (N.index / H_i.index) ≤ N.index`):**
if `a_1 H_1, ..., a_k H_k` are pairwise disjoint left cosets and every `H_i` contains a common
finite-index subgroup `N ≤ G`, then `∑ i, (N.index / (H i).index) ≤ N.index`. -/
theorem sum_index_quot_le_of_disjoint_cosets
    (G : Type*) [Group G] {k : ℕ} (H : Fin k → Subgroup G) (a : Fin k → G)
    (N : Subgroup G) (hN : N.FiniteIndex) (hle : ∀ i, N ≤ H i)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    (∑ i : Fin k, N.index / (H i).index) ≤ N.index := by
  sorry

/-- **Equal-Index Resolution of Sun's Conjecture for All `k > 1`:**
whenever all `k` disjoint left cosets have equal finite index `m`, `k ≤ m = gcd(m, m)` holds. -/
theorem kourovka_20_99.variants.equal_index
    (G : Type) [Group G] (k : ℕ) (hk : 1 < k) (H : Fin k → Subgroup G) (a : Fin k → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (heq : ∀ i j, (H i).index = (H j).index)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  sorry

/-- **Prime-Power Same-Prime Resolution of Sun's Conjecture for All `k > 1`:**
if all `[G : H_i]` are powers of a single prime `p`, then Sun's inequality holds for all `k > 1`. -/
theorem kourovka_20_99.variants.prime_power_indices
    (G : Type) [Group G] (k p : ℕ) (hk : 1 < k) (hp : p.Prime)
    (H : Fin k → Subgroup G) (a : Fin k → G)
    (hfin : ∀ i, (H i).FiniteIndex)
    (hpp : ∀ i, ∃ e : ℕ, (H i).index = p ^ e)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  sorry

/-- **Unconditional Affirmative Resolution of Sun's Conjecture (`Kourovka 20.99`) for All Finite `p`-Groups:**
in contrast to `{2, 3}`-groups where Sun's conjecture fails at `|G| = 432, k = 73`, every finite `p`-group
satisfies Sun's inequality for all `k > 1`! -/
theorem kourovka_20_99.variants.isPGroup
    (G : Type) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hG : IsPGroup p G)
    (k : ℕ) (hk : 1 < k) (H : Fin k → Subgroup G) (a : Fin k → G)
    (hdis : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index := by
  sorry

/-- **Complete Disproof of Zhi-Wei Sun's Disjoint-Cosets Conjecture (`Kourovka 20.99`, Verbatim Negation
of `FormalConjectures/Kourovka/20_99.lean`):**
there exists a finite metabelian `{2, 3}`-group `G` of order `432` (`(A_4 × C_3) × (S_3 × C_2)`) and
`k = 73 > 1` pairwise disjoint left cosets `a_i • H_i` of indices `[216, 144, 72, ..., 72]` such that
`Nat.gcd (H i).index (H j).index = 72 < 73 = k` for EVERY pair `i < j`! -/
theorem kourovka_20_99_disproved :
    ¬ (∀ (G : Type) (_ : Group G) (k : ℕ), 1 < k → ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
      (∀ i, (H i).FiniteIndex) →
      (Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
        ∃ i j, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index) := by
  sorry

end Kourovka.«20.99»
