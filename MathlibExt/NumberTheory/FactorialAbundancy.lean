/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The factorial lower bound for the abundancy index

## References

* W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
  §2, p. 2, paragraph before Property 2.1.
-/

namespace MetaMathlibExt

open Finset Filter

private lemma index_eq_reciprocals {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∑ d ∈ n.divisors, (d : ℚ)⁻¹ := by
  rw [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_eq_sum_div,
    Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, div_right_comm,
    div_self (by exact_mod_cast hn), one_div]

/-- **Factorial abundancy dominates the harmonic numbers.** For every natural $n$, the sum
of the first $n$ reciprocals is at most the sum of the divisors of $n!$ divided by $n!$.

Source: W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
§2, p. 2, paragraph before Property 2.1 (the factorial bound for $n \ge 2$).
The Lean statement also covers $n = 0$ and $n = 1$. -/
public theorem harmonic_le_factorial_abundancy (n : ℕ) :
    harmonic n ≤ n.factorial.abundancyIndex := by
  rw [harmonic_eq_sum_Icc, index_eq_reciprocals (Nat.factorial_ne_zero _)]
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) h₂, Nat.factorial_ne_zero _⟩

/-- **Unboundedness of the abundancy index.** For every rational bound $B$ there is a positive
integer $m$ whose divisor sum divided by $m$ exceeds $B$.

Source: W. G. Stanton and J. A. Holdener, [*Abundancy “Outlaws”*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Holdener/holdener7.pdf),
§2, p. 2, paragraph before Property 2.1. -/
public theorem exists_lt_abundancy_index (B : ℚ) : ∃ m : ℕ, 0 < m ∧ B < m.abundancyIndex := by
  obtain ⟨n,hn⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (B : ℝ)).exists
  have he : (harmonic n : ℝ) = ∑ i ∈ range n, (1 / (i + 1) : ℝ) := by
    simp [harmonic, one_div]
  rw [← he] at hn
  exact ⟨n.factorial, Nat.factorial_pos _, (by exact_mod_cast hn : B < harmonic n).trans_le
    (harmonic_le_factorial_abundancy n)⟩

end MetaMathlibExt
