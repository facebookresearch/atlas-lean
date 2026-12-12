/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the bounded circular-permutation generating function

The tests calculate coefficients through and beyond the cutoff for three points,
and check the singleton boundary.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 7.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq

open MetaMathlibExt

private theorem weight_two (x : ℚ) :
    ∑ σ : Equiv.Perm (Fin 2), x ^ excedanceCount 2 σ = 1 + x := by
  classical
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  have hi : excedanceCount 2 1 = 0 := by decide
  have hs : excedanceCount 2 (Equiv.swap 0 1) = 1 := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [hu]
  simp [hi, hs, hne]

example (x : ℚ) :
    PowerSeries.coeff 0
      (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 3) x 1) = 0 := by
  rw [circularRMinusPermEGF_eq x 3 (by decide)]
  simp only [map_add, map_sum, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  simp

example (x : ℚ) :
    PowerSeries.coeff 1
      (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 3) x 1) = 1 := by
  rw [circularRMinusPermEGF_eq x 3 (by decide)]
  simp only [map_add, map_sum, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  simp

example (x : ℚ) :
    PowerSeries.coeff 2
      (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 3) x 1) = x / 2 := by
  rw [circularRMinusPermEGF_eq x 3 (by decide)]
  simp only [map_add, map_sum, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  norm_num [excedanceCount, smul_eq_mul]
  ring

example (x : ℚ) :
    PowerSeries.coeff 3
      (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 3) x 1) =
      (x + x ^ 2) / 6 := by
  rw [circularRMinusPermEGF_eq x 3 (by decide)]
  simp only [map_add, map_sum, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  norm_num [weight_two, smul_eq_mul, Nat.factorial]
  ring

example (x : ℚ) :
    PowerSeries.coeff 4
      (permExcedanceCycleEGF
        (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 3) x 1) = 0 := by
  rw [circularRMinusPermEGF_eq x 3 (by decide)]
  simp only [map_add, map_sum, PowerSeries.coeff_X, PowerSeries.coeff_C_mul_X_pow]
  norm_num

example (x : ℚ) :
    permExcedanceCycleEGF
      (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ 1) x 1 = PowerSeries.X := by
  rw [circularRMinusPermEGF_eq x 1 (by decide)]
  simp

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
