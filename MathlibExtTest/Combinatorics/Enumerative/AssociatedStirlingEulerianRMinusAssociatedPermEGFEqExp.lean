/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

/-!
# Tests for the bounded-cycle exponential generating function

At excedance weight `2`, the cutoffs `2` and `3` give different exponential
polynomials, retaining both fixed points and nontrivial cycles.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorems 11 and 15.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp

open MetaMathlibExt

/-- With cycle weight `q = 3`, cycle lengths at most two and `x = 2`, the series is
`exp (3 (u + u ^ 2))`. -/
example : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3 =
    PowerSeries.subst (PowerSeries.C (3 : ℚ) * (PowerSeries.X + PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ) := by
  have h := rMinusAssociatedPermEGF_q_eq_exp (2 : ℚ) 3 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  simp only [← map_mul] at h
  norm_num at h
  exact h

example : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 1 =
    PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2) (PowerSeries.exp ℚ) := by
  have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 2 (by decide)
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  simp only [← map_mul] at h
  norm_num at h
  exact h

example : permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 3) (2 : ℚ) 1 =
    PowerSeries.subst (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3)
      (PowerSeries.exp ℚ) := by
  have h2 : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      decide
    have he : excedanceCount 2 (Equiv.swap 0 1) = 1 := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hi : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    rw [hu, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
      Finset.sum_singleton, he, hi]
    norm_num
  have hs : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 3 (by decide)
  norm_num only [hs, Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    Finset.sum_singleton, h2, Nat.factorial, smul_eq_mul] at h
  norm_num [excedanceCount, smul_eq_mul] at h
  simpa only [add_assoc] using h

end AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
end MathlibExtTest.Combinatorics.Enumerative
