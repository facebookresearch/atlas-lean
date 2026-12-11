/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
import Mathlib.Tactic.NormNum

/-!
# Tests for the primitive of the Eulerian generating function

The cubic coefficient is checked over the rationals and over a product ring with a
noninvertible Eulerian parameter.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated Stirling Eulerian
  Numbers and Their q-Analogues*, Journal of Integer Sequences 28 (2025), Article 25.5.7,
  Corollary 13.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive

open MetaMathlibExt PowerSeries

private theorem rational_cubic_coefficient (P : PowerSeries ℚ)
    (hP0 : constantCoeff P = 0)
    (hP : derivative P = permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1) :
    coeff 3 (subst (C 2 * P - X) (exp ℚ)) = 13 / 6 := by
  have hsum : (∑ σ : Equiv.Perm (Fin 3), (2 : ℚ) ^ excedanceCount 3 σ) = 13 := by decide +kernel
  have h := exp_eulerianEGF_primitive (2 : ℚ) P hP0 hP
  have hc : coeff 3 (permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1) = 13 / 6 := by
    rw [coeff_permExcedanceCycleEGF]
    simp only [Finset.filter_true, one_pow, mul_one, hsum]
    norm_num [Nat.factorial]
  have hx : (2 : ℚ) - 1 = 1 := by norm_num
  simpa only [hx, map_one, one_mul] using (congrArg (coeff 3) h).trans hc

private theorem nonunit_cubic_coefficient (P : PowerSeries (ℚ × ℚ))
    (hP0 : constantCoeff P = 0)
    (hP : derivative P = permExcedanceCycleEGF (fun _ _ => True) ((2, 0) : ℚ × ℚ) 1) :
    coeff 3 (subst (C (2, 0) * P - C (1, -1) * X) (exp (ℚ × ℚ))) =
      (13 / 6, 1 / 6) := by
  have hsum : (∑ σ : Equiv.Perm (Fin 3), ((2, 0) : ℚ × ℚ) ^ excedanceCount 3 σ) =
      (13, 1) := by decide +kernel
  have h := exp_eulerianEGF_primitive ((2, 0) : ℚ × ℚ) P hP0 hP
  have hc : coeff 3 (permExcedanceCycleEGF (fun _ _ => True) ((2, 0) : ℚ × ℚ) 1) =
      (13 / 6, 1 / 6) := by
    rw [coeff_permExcedanceCycleEGF]
    simp only [Finset.filter_true, one_pow, mul_one, hsum]
    norm_num [Nat.factorial]
  have hx : ((2, 0) : ℚ × ℚ) - 1 = (1, -1) := by decide +kernel
  simpa only [hx] using (congrArg (coeff 3) h).trans hc

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
