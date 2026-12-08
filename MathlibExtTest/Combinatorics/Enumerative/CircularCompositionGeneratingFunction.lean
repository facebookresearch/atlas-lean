/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction

/-! # Circular-composition generating-function regressions -/

namespace MetaMathlibExt

-- For m = 1 the exponent is zero and there is no empty circular composition.
example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 1 0 n : ℚ)) =
      PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A))⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 1) (q := 0) (by decide)

-- The q = 0 and q = 1 branches for m = 2 differ by a factor of the part series.
example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 0 n : ℚ)) =
      PowerSeries.X * partSeries (setMultiplicity A) *
        PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A) ^ 2)⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 2) (q := 0) (by decide)

example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 1 n : ℚ)) =
      PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A) ^ 2)⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 2) (q := 1) (by decide)

-- The seven nonempty cut sets of a three-edge circle are all allowed for m = 1.
example : circularCompositionCountMod (setMultiplicity Set.univ) 1 0 3 = 7 := by
  simp only [circularCompositionCountMod_eq_sum, setMultiplicity_eq_ite, Set.mem_univ, ite_true]
  decide +kernel

-- There are three choices of a single cut in a circle of length three.
example : circularCompositionCountMod (setMultiplicity ({0, 3} : Set ℕ)) 2 1 3 = 3 := by
  simp only [circularCompositionCountMod_eq_sum, circularPartSize_eq_min, setMultiplicity_eq_ite]
  decide +kernel

example : circularCompositionCountMod (setMultiplicity ({0, 3} : Set ℕ)) 2 0 3 = 0 := by
  simp only [circularCompositionCountMod_eq_sum, circularPartSize_eq_min, setMultiplicity_eq_ite]
  decide +kernel

open PowerSeries

-- The empty tuple contributes 1 in residue zero, even if no positive parts are allowed.
example :
    coeff 0 (PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity ∅) 2 0 n : ℚ))) =
      coeff 0 (partSeries (setMultiplicity ∅) ^ 0 *
        (1 - partSeries (setMultiplicity ∅) ^ 2)⁻¹) := by
  trans (1 : ℚ)
  · rw [coeff_mk]
    exact_mod_cast (show compositionCountMod (setMultiplicity ∅) 2 0 0 = 1 by
      simp only [compositionCountMod_eq_sum, setMultiplicity_eq_ite]
      decide +kernel)
  · have h0 : (partSeries (setMultiplicity ∅)).constantCoeff = 0 := by
      simp [← coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, h0]

-- When only 1 is allowed, 1+1+1 is the only composition of 3. Its length is odd;
-- on the rational side the coefficient comes from the first nonconstant term of (1-X²)⁻¹.
example :
    coeff 3 (PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity {1}) 2 1 n : ℚ))) =
      coeff 3 (partSeries (setMultiplicity {1}) ^ 1 *
        (1 - partSeries (setMultiplicity {1}) ^ 2)⁻¹) := by
  trans (1 : ℚ)
  · rw [coeff_mk]
    exact_mod_cast (show compositionCountMod (setMultiplicity {1}) 2 1 3 = 1 by
      simp only [compositionCountMod_eq_sum, setMultiplicity_eq_ite]
      decide +kernel)
  · have hp : partSeries (setMultiplicity {1}) = (X : PowerSeries ℚ) := by
      apply PowerSeries.ext
      intro d
      simp only [coeff_partSeries, setMultiplicity_eq_ite, Set.mem_singleton_iff, coeff_X]
      by_cases hd : d = 1 <;> simp [hd]
    rw [hp, pow_one, coeff_succ_X_mul]
    let F := (1 - (X : PowerSeries ℚ) ^ 2)⁻¹
    have h : (1 - X ^ 2) * F = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    have hF : coeff 0 F = 1 := by
      simp [F, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    symm
    simpa [sub_mul, coeff_X_pow_mul', hF, sub_eq_zero, coeff_one] using congrArg (coeff 2) h

example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (compositionCountMod (setMultiplicity A) 2 1 n : ℚ)) =
      partSeries (setMultiplicity A) * (1 - partSeries (setMultiplicity A) ^ 2)⁻¹ := by
  simpa using compositionCountMod_generatingFunction A (m := 2) (q := 1) (by decide)

end MetaMathlibExt
