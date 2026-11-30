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

private def reflectionLengths : Lengths := ⟨2, 8, 12, by decide, by decide, by decide⟩

private theorem model_spread_pos (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    0 < observationSpread L μ v d := by
  let Q := weightedGaussianObservation (placementMeasure L) μ v d
  let R : Measure ℝ := volume.restrict (Set.Ioc L.a L.e)
  have hQR : Q ≪ R := (tilted_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hb : ∀ᵐ x ∂Q, x ∈ Set.Ioc L.a L.e := hQR.ae_le (ae_restrict_mem measurableSet_Ioc)
  have hL : MemLp (id : ℝ → ℝ) 2 Q := MemLp.of_bound (by fun_prop) (max |L.a| |L.e|)
    (hb.mono fun _ hx => abs_le_max_abs_abs hx.1.le hx.2)
  have hne (c : ℝ) : ∀ᵐ x ∂Q, x ≠ c := by
    apply (hQR.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).ae_le
    change ∀ᵐ x : ℝ ∂volume, x ≠ c
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (Real.volume_singleton (a := c))
  apply Real.sqrt_pos.mpr
  change 0 < Var[id; Q]
  refine (variance_nonneg _ _).lt_of_ne' fun hz => ?_
  obtain ⟨x, heq, hneq⟩ := ((ae_eq_integral_of_variance_eq_zero hL hz).and (hne _)).exists
  exact hneq heq

private theorem separated_pairs : dispersity (![-3, -5] : Fin 2 → ℝ) ![1, -1] = 0 := by
  let x : Fin 2 → ℝ := ![-3, -5]
  let y : Fin 2 → ℝ := ![1, -1]
  let δ := fun t => |empCDF x t - empCDF y t|
  have hband (a : Fin 2 → ℝ) (t : ℝ) : empCDF a t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by unfold empCDF; positivity, ?_⟩
    unfold empCDF
    apply (div_le_one (by norm_num : (0 : ℝ) < (2 : ℕ))).mpr
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => a i ≤ t)).trans_eq (by simp)
  have hb : BddAbove (Set.range δ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact abs_le.mpr ⟨by linarith [(hband x t).1, (hband y t).2],
      by linarith [(hband x t).2, (hband y t).1]⟩
  have ht : δ (-2) = 1 := by
    simp only [δ, empCDF_eq_sum_div, Fin.sum_univ_succ, x, y, Finset.univ_unique,
      Finset.sum_singleton, Matrix.cons_val_zero]
    norm_num
  have hl := le_ciSup hb (-2 : ℝ)
  change δ (-2) ≤ ⨆ t, δ t at hl
  rw [ht] at hl
  exact le_antisymm (sub_nonpos.mpr hl) (dispersity_mem x y).1

/-- A nonzero observed spread equal to the model spread gives full variation. Reflecting the
first sample about length 8 or 12 while subtracting its *raw* mean then distinguishes both
ends: the first orientation rejects the edge, and the second receives the maximum score. -/
theorem raw_pair_reflection :
    let s := observationSpread reflectionLengths 8 9 4
    let x : Fin 2 → ℝ := ![5, 7]
    let y : Fin 2 → ℝ := ![6, 4]
    0 < s ∧ linkScore reflectionLengths 8 9 4 s true x y = 0 ∧
      linkScore reflectionLengths 8 9 4 s false x y = 2 := by
  intro s x y
  have hs : 0 < s := model_spread_pos _ _ _ _
  have hv : variation s s = 1 := by simp [variation, hs, div_self hs.ne']
  have mx : (∑ i, x i) / 2 = 6 := by norm_num [x, Fin.sum_univ_succ]
  have my : (∑ i, y i) / 2 = 5 := by norm_num [y, Fin.sum_univ_succ]
  have y' : (fun i => y i - 5) = (![1, -1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [y]
  have xs : (fun i => (8 - x i) - 6) = (![-3, -5] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [x]
  have xl : (fun i => (12 - x i) - 6) = (![1, -1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [x]
  refine ⟨hs, ?_, ?_⟩
  · change edgeScore (variation s s)
      (dispersity (fun i => 8 - x i - (∑ j, x j) / 2) (fun i => y i - (∑ j, y j) / 2)) = 0
    rw [mx, my, xs, y', hv, separated_pairs]
    norm_num [edgeScore]
  · change edgeScore (variation s s)
      (dispersity (fun i => 12 - x i - (∑ j, x j) / 2) (fun i => y i - (∑ j, y j) / 2)) = 2
    rw [mx, my, xl, y', hv, identical_sample]
    norm_num [edgeScore]

end DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeScore
