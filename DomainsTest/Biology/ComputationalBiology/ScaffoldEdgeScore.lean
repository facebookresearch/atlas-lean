/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ScaffoldEdgeScore

/-! # Placement, density units, and strict score thresholds -/

open Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeScore

open scoped NNReal

private instance : NeZero (9 : ℝ≥0) := ⟨by norm_num⟩

private def unequal : Lengths := ⟨2, 5, 9, by decide, by decide, by decide⟩
private def minimal : Lengths := ⟨1, 1, 1, by decide, by decide, by decide⟩

/-- Asymmetric trapezoid: outside, endpoints, fractional slopes, and both shoulders. -/
theorem weight_profile : placement unequal 2 = 0 ∧ placement unequal 3 = 0 ∧
    placement unequal (9 / 2) = 3 / 2 ∧ placement unequal 7 = 4 ∧ placement unequal 10 = 4 ∧
    placement unequal 11 = 4 ∧ placement unequal (27 / 2) = 3 / 2 ∧ placement unequal 15 = 0 := by
  norm_num [placement, unequal]

/-- The shortest possible contigs produce a triangle, not a zero normalizer. -/
theorem triangular_case : minimal.b = minimal.c ∧ placement minimal 2 = 1 ∧
    0 < shiftedGaussianMass (placementMeasure minimal) 8 9 4 := by
  exact ⟨by rfl, by norm_num [minimal, placement], mass_pos _ _ _ _⟩

/-- For `σ=3`, omitting the density Jacobian triples every endpoint term. -/
theorem density_units (y : ℝ) : gaussianPDFReal 0 1 ((y - 8) / 3) =
    3 * gaussianPDFReal 8 9 y := by
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) (c := (3 : ℝ)) (by norm_num) (y - 8)
  norm_num [← div_eq_inv_mul, gaussianPDFReal_sub] at h
  rw [show (9 : ℝ≥0) = ⟨9, by norm_num⟩ from by apply Subtype.ext; norm_num [NNReal.coe_mk],
    show (y - 8) / 3 = 1 / 3 * (y - 8) by ring]
  exact h
/-- All four distinct physical endpoints contribute with their signs for an asymmetric pair. -/
theorem unequal_curvature : deriv (deriv (shiftedGaussianMass (placementMeasure unequal) 8 9)) 4 =
    gaussianPDFReal 8 9 7 + gaussianPDFReal 8 9 19 - gaussianPDFReal 8 9 11 -
      gaussianPDFReal 8 9 15 := by
  rw [(hasDerivAt_deriv_mass unequal 8 9 4).deriv]
  norm_num [boundaryDensity, Lengths.a, Lengths.b, Lengths.c, Lengths.e, unequal]

/-- Both ratio directions give the same result. Zero spreads explicitly score zero, even when
both model and observation have zero spread. -/
theorem ratio_checks : variation 4 3 = 3 / 4 ∧ variation 3 4 = 3 / 4 ∧ variation 0 0 = 0 ∧
    variation 4 0 = 0 ∧ variation 0 4 = 0 := by norm_num [variation]

/-- Reaching the threshold is not enough in either coordinate; both above it and both perfect
are accepted. -/
theorem threshold_checks : edgeScore (1 / 2) 1 = 0 ∧ edgeScore 1 (1 / 2) = 0 ∧
    edgeScore (3 / 4) (2 / 3) = 17 / 12 ∧ edgeScore 1 1 = 2 := by norm_num [edgeScore]

/-- Identical empirical CDFs attain perfect similarity, including for repeated values. -/
theorem identical_sample {n : ℕ} [NeZero n] (x : Fin n → ℝ) : dispersity x x = 1 := by
  simp [dispersity]

/-- A half-unit CDF gap from a tied two-observation sample yields a half-unit similarity,
exactly the rejection threshold. -/
theorem half_gap : dispersity (![0, 0] : Fin 2 → ℝ) ![0, 2] = 1 / 2 := by
  let X : Fin 2 → ℝ := ![0, 0]
  let Y : Fin 2 → ℝ := ![0, 2]
  have hh (t : ℝ) : |empCDF X t - empCDF Y t| = if 0 ≤ t ∧ t < 2 then 1 / 2 else 0 := by
    simp only [empCDF_eq_sum_div, Fin.sum_univ_succ, X, Y, Matrix.cons_val_zero,
      Finset.univ_unique, Finset.sum_singleton]
    by_cases h : 0 ≤ t
    · by_cases h' : 2 ≤ t
      · norm_num [h, h', not_lt.mpr h']
      · norm_num [h, h', lt_of_not_ge h']
    · have h' : ¬ (2 : ℝ) ≤ t := by linarith
      norm_num [h, h']
  change 1 - (⨆ t : ℝ, |empCDF X t - empCDF Y t|) = 1 / 2
  have hu (t : ℝ) : |empCDF X t - empCDF Y t| ≤ 1 / 2 := by rw [hh]; split <;> norm_num
  have hl := le_ciSup (f := fun t : ℝ => |empCDF X t - empCDF Y t|)
    (show BddAbove _ from ⟨1 / 2, by rintro _ ⟨t, rfl⟩; exact hu t⟩) 0
  rw [hh] at hl
  norm_num at hl
  linarith [ciSup_le hu]

/-- No paired observations never produce an accepted edge. -/
theorem empty_score (x y : Fin 0 → ℝ) : linkScore unequal 8 9 4 3 true x y = 0 := by
  simp [linkScore]

/-- The raw-coordinate composite rejects a zero measured spread even with nonempty samples. -/
theorem no_spread (x y : Fin 2 → ℝ) : linkScore unequal 8 9 4 0 false x y = 0 := by
  norm_num [linkScore, variation, edgeScore]

end DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeScore
