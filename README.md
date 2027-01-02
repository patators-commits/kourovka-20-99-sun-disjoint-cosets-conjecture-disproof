# Disproof of Zhi-Wei Sun's Disjoint Cosets Conjecture (`Kourovka Notebook 20.99`, `2004`) and Affirmative Resolution for All Finite $p$-Groups

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25827315.svg)](https://doi.org/10.5281/zenodo.25827315)
[![arXiv 2612.50106](https://img.shields.io/badge/arXiv-2612.50106_%5Bmath.CO%2C_math.GR%5D-b31b1b)](https://arxiv.org/abs/2612.50106)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` + `Mathlib v4.37.1` formalization (`0 sorry`, `0 native_decide`, `~3.8 s` trusted kernel verification, `7` theorems in `Kourovka.P20_99`) **completely refuting** Zhi-Wei Sun's 22-year-old prize conjecture on pairwise disjoint left cosets (`FormalConjectures/Kourovka/20_99.lean`) while establishing its exact structural boundary (`p`-groups vs `{2, 3}`-groups).

## Mathematical Summary

Zhi-Wei Sun (2004; *Int. J. Math.* 2006; *Kourovka Notebook* Problem `20.99`) conjectured that if $a_1 H_1, \dots, a_k H_k$ ($k > 1$) are pairwise disjoint left cosets of finite-index subgroups in a group $G$, then $\gcd([G : H_i], [G : H_j]) \ge k$ for some $1 \le i < j \le k$. Prior literature confirmed the conjecture for $k \in \{2, 3, 4\}$ (W.-J. Zhu, 2008) and for finite $p$-groups.

1. **Why $p$-Groups Satisfy Sun's Conjecture (`kourovka_20_99.variants.isPGroup`):**
   Reciprocal index packing (`sum_index_quot_le_of_disjoint_cosets` & `large_pair`) forces **at least two** cosets $i < j$ to satisfy $\min([G : H_i], [G : H_j]) \ge k$ in *every* group $G$. When all indices are powers of a single prime $p$, $\gcd(p^u, p^v) = \min(p^u, p^v) \ge k$.
2. **Why Metabelian $\{2, 3\}$-Groups Refute Sun's Conjecture (`kourovka_20_99_disproved`):**
   In the finite metabelian $\{2, 3\}$-group
   $$G = X \times Y = (A_4 \times C_3) \times (S_3 \times C_2), \qquad |G| = 36 \times 12 = 432,$$
   we construct **$k = 73$ pairwise disjoint left cosets** consisting of:
   - $1$ left coset of size $2$ (**index $216 = 3 \cdot 72$**),
   - $1$ left coset of size $3$ (**index $144 = 2 \cdot 72$**),
   - $71$ left cosets of size $6$ (**index $72$**),
   covering $2 + 3 + 71 \times 6 = 431 = 432 - 1$ elements of $G$. The two large indices $216$ and $144$ satisfy $\min(216, 144) = 144 \ge 73$, yet **every one of the $\binom{73}{2} = 2628$ pairs $i < j$ satisfies**
   $$\gcd([G : H_i], [G : H_j]) = 72 < 73 = k!$$
   *(An independent second counterexample in $(S_4 \times C_3) \times (S_3 \times C_2)$ of order $864 = 72 \times 12$ at $k = 145 > \gcd = 144$ was also discovered and archived during independent computational verification).*

- **Author:** Aleksei Voskresenskii (`ORCID 0009-0001-8385-9704`)
- **Theoretical Anchor (`L1`):** A. Voskresenskii, *Action Sufficiency, Resource Economy, and Distributed Intelligence*, Zenodo (`10.5281/zenodo.25601138`, 2026).

## Independent 3-Kernel Verification

- Verified across `Lean v4.37.1`, `NanoDa`, and `con-ron` via `./scripts/verify-comparator.sh` (compatible with the [Palomar Registry](https://submit.palomar-registry.org/)).

## Consolidated arXiv Preprint

- A. Voskresenskii, *Disproof of Sun's Disjoint Cosets Conjecture and Eight Further Machine-Verified Results on the Kourovka Notebook*, [`arXiv:2612.50106 [math.CO, math.GR]`](https://arxiv.org/abs/2612.50106) · [CERN Zenodo DOI `10.5281/zenodo.25827960`](https://doi.org/10.5281/zenodo.25827960).
