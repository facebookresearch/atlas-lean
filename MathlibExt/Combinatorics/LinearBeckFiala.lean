/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Komlos.Main

/-!
# Linear Beck–Fiala systems

`AIM-COMBINATORICS-0044` (AIM Hereditary discrepancy and factorization norms, item 1.7): for a
`t`-sparse matrix (rows and columns) in which every pair of rows intersects in at most one
element, the discrepancy bound improves from `O(√(t log t))` to `O(√t)`, with one absolute
constant. UnsolvedMath record `AIM-COMBINATORICS-0044`, dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`conjecture_holds` proves this with the constant `36`. Each column of the incidence matrix
`A i j = [j ∈ S i]` has Euclidean norm at most `√t`, because each element lies in at most `t`
of the sets, so the scaled Komlós bound `Komlos.discrepancy_le_of_forall_sum_sq_le` gives signs
with `|∑ j ∈ S i, ε j| ≤ 36 * √t` for every `i`. The proof uses only this column condition: the
bound on the sizes of the sets and the condition that two sets share at most one element, both
part of the statement, are not needed.

## References

* S. R. Karingula and S. Lovett, *An elementary proof of the Komlós conjecture*,
  arXiv:2609.20979v2 (2026), Theorem 1.2: the Komlós bound with constant `36`, formalized in
  `MathlibExt.Combinatorics.Komlos`.
* S. Guo, E. X. Fang and J. Lu, *Vector balancing via directional total variation*,
  arXiv:2609.11189 (2026), Theorem 1.1 and Corollary 1.2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearBeckFialaWanted

open scoped BigOperators

/-- **Linear Beck–Fiala conjecture.** This is the statement that there is a real constant
$C > 0$ such that the following holds for all natural numbers $n$, $m$ and $t \ge 1$. Let
$S_1, \dots, S_n$ be subsets of $\{1, \dots, m\}$ such that each $S_i$ has at most $t$ elements,
each element of $\{1, \dots, m\}$ lies in at most $t$ of the sets $S_i$, and $S_i$ and $S_{i'}$
have at most one common element whenever $i \ne i'$. Then there are signs
$\varepsilon_1, \dots, \varepsilon_m \in \{1, -1\}$ such that
$\left|\sum_{j \in S_i} \varepsilon_j\right| \le C\sqrt{t}$ for every $i$.

In matrix terms: a $t$-sparse $0/1$ matrix (in rows and columns) in which every two rows share
at most one nonzero entry has discrepancy $O(\sqrt{t})$, improving the general bound
$O(\sqrt{t \log t})$.

Source: AIM-COMBINATORICS-0044__20000919; AIM Hereditary discrepancy, item 1.7. -/
def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (n m t : ℕ), 0 < t →
    ∀ incidence : Fin n → Finset (Fin m),
      (∀ i, (incidence i).card ≤ t) →
      (∀ j, (Finset.univ.filter (fun i => j ∈ incidence i)).card ≤ t) →
      (∀ i₁ i₂, i₁ ≠ i₂ → ((incidence i₁ ∩ incidence i₂).card) ≤ 1) →
      ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ∀ i, |∑ j ∈ incidence i, ε j| ≤ C * Real.sqrt t

/--
**Linear Beck–Fiala systems have discrepancy $O(\sqrt{t})$.** There is a real constant $C > 0$
such that the following holds for all natural numbers $n$, $m$ and $t \ge 1$. Let
$S_1, \dots, S_n$ be subsets of $\{1, \dots, m\}$ such that each $S_i$ has at most $t$ elements,
each element of $\{1, \dots, m\}$ lies in at most $t$ of the sets $S_i$, and $S_i$ and $S_{i'}$
have at most one common element whenever $i \ne i'$. Then there are signs
$\varepsilon_1, \dots, \varepsilon_m \in \{1, -1\}$ such that
$\left|\sum_{j \in S_i} \varepsilon_j\right| \le C\sqrt{t}$ for every $i$.

Guo, Fang and Lu prove that every $0/1$ matrix with at most $t$ nonzero entries in each column
has discrepancy less than $3\sqrt{2\pi t}$ (arXiv:2609.11189, Corollary 1.2 of their Komlós
bound, Theorem 1.1; Karingula and Lovett give an elementary proof of the Komlós bound with
constant 36, arXiv:2609.20979). Linear systems with $t$-sparse rows and columns are a special
case.

Source: Shengtao Guo, Ethan X. Fang and Junwei Lu,
Vector balancing via directional total variation, arXiv:2609.11189 (2026),
https://arxiv.org/abs/2609.11189. Moved from `OpenConjectures/Combinatorics/LinearBeckFiala`.
-/
theorem conjecture_holds : conjecture := by
  classical
  refine ⟨36, by norm_num, ?_⟩
  intro n m t _ incidence _ hcol _
  let A : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => if j ∈ incidence i then 1 else 0
  have hA : ∀ j, ∑ i, A i j ^ 2 ≤ Real.sqrt t ^ 2 := by
    intro j
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum : ∑ i, A i j ^ 2 = ((Finset.univ.filter fun i => j ∈ incidence i).card : ℝ) := by
      simp [A, ite_pow, Finset.sum_boole]
    rw [hsum]
    exact_mod_cast hcol j
  obtain ⟨ε, hε, hbd⟩ := Komlos.discrepancy_le_iff.1
    (Komlos.discrepancy_le_of_forall_sum_sq_le A (Real.sqrt_nonneg _) hA)
  rw [Komlos.colouringDiscrepancy_le_iff (by positivity)] at hbd
  refine ⟨ε, hε, fun i => ?_⟩
  have hrow : ∑ j, A i j * ε j = ∑ j ∈ incidence i, ε j := by
    simp [A, ite_mul, Finset.sum_ite_mem]
  rw [← hrow]
  exact hbd i

end MathlibExt.Combinatorics.LinearBeckFialaWanted
