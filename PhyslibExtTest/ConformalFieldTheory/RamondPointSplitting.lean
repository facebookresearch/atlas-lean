/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.RamondPointSplitting
import Mathlib.Tactic.NormNum

/-! Diagnostics for the prescribed Ramond contraction and actual point splitting. -/

open ConformalFieldTheory.Ramond
open Filter
open scoped Topology
open ComplexOrder

private lemma sqrt_four : Complex.sqrt (4 : ℂ) = 2 := by
  have h : (0 : ℂ) ≤ 4 := RCLike.nonneg_iff_exists_ofReal.mpr
    ⟨(4 : ℝ), by norm_num, by norm_num⟩
  rw [Complex.sqrt_of_nonneg h]
  have hr : Real.sqrt (4 : ℝ) = 2 := by
    have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [hr]

-- A separated pair checks both the prescribed Ramond kernel and its plane subtraction.
example : ramondContraction 1 4 = (-5 / 12 : ℂ) := by
  norm_num [ramondContraction, sqrt_four]

example : subtractedContraction 1 4 = (-1 / 12 : ℂ) := by
  norm_num [subtractedContraction, ramondContraction, sqrt_four]

-- This statement checks the actual complex derivative at coincidence.
example : HasDerivAt (subtractedContraction 1) (-1 / 8 : ℂ) 1 := by
  have h := hasDerivAt_subtractedContraction (z := 1) (w := 1)
    (by norm_num) (Or.inl (by norm_num))
  refine h.congr_deriv ?_
  norm_num [regularDerivative]

example : splitStress 1 1 = (1 / 16 : ℂ) := by
  rw [splitStress_self (Or.inl (by norm_num))]
  norm_num

-- The inverse-square spatial dependence fixes the normalization beyond the unit point.
example : splitStress 4 4 = (1 / 256 : ℂ) := by
  rw [splitStress_self (Or.inl (by norm_num))]
  norm_num

example : Tendsto (splitStress 1) (𝓝[≠] 1) (𝓝 (1 / 16 : ℂ)) := by
  simpa using ramondStress_punctured_limit (z := 1) (Or.inl (by norm_num))

#print axioms ConformalFieldTheory.Ramond.ramondContraction_skew
#print axioms ConformalFieldTheory.Ramond.subtractedContraction_eq_regular
#print axioms ConformalFieldTheory.Ramond.hasDerivAt_regularContraction
#print axioms ConformalFieldTheory.Ramond.hasDerivAt_subtractedContraction
#print axioms ConformalFieldTheory.Ramond.deriv_subtractedContraction
#print axioms ConformalFieldTheory.Ramond.regularDerivative_self
#print axioms ConformalFieldTheory.Ramond.splitStress_self
#print axioms ConformalFieldTheory.Ramond.ramondStress_limit
#print axioms ConformalFieldTheory.Ramond.ramondStress_punctured_limit
