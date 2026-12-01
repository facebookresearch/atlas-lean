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

open MathlibExt.Probability.Causality (popMean popVar)

/-- With fewer than two pairs the sample SD is not estimable; the score explicitly rejects. -/
theorem undersampled_scores (x y : Fin 0 → ℝ) (a b : Fin 1 → ℝ) :
    linkScore unequal 8 9 4 x y = 0 ∧ linkScore unequal 8 9 4 a b = 0 := by
  norm_num [linkScore]

/-- Identical gap-facing distance sums have zero observed spread, even with two pairs. -/
theorem constant_lengths : linkScore unequal 8 9 4 (![2, 3] : Fin 2 → ℝ) ![4, 5] = 0 := by
  have hd : (fun i => (![4, 5] : Fin 2 → ℝ) i - (![2, 3] : Fin 2 → ℝ) i) = fun _ => 2 := by
    ext i; fin_cases i <;> norm_num
  norm_num [linkScore, pairedSpread, hd, popVar, popMean, Fin.sum_univ_succ, variation, edgeScore]

private def reflectionLengths : Lengths := ⟨1, 8, 12, by decide, by decide, by decide⟩

private theorem model_spread_pos (L : Lengths) (μ : ℝ) (v : ℝ≥0) [NeZero v] (d : ℝ) :
    0 < observationSpread L μ v d := by
  let Q := weightedGaussianObservation (placementMeasure L) μ v d
  let R : Measure ℝ := volume.restrict (Set.Ioc L.a L.e)
  have hQR : Q ≪ R := (tilted_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have hL : MemLp (id : ℝ → ℝ) 2 Q := memLp_id_gaussianLocationPosterior _ _ _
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

/-- For these two real pairs, reflecting about *any* first-contig length and centering gives
exactly the centered second sample. The n−1 sample variance of the gap-excluded lengths is 8,
not the variance of `x+y` (which vanishes). The variation uses that measured SD, not a free input. -/
theorem raw_pair_reflection :
    let x : Fin 2 → ℝ := ![5, 7]
    let y : Fin 2 → ℝ := ![6, 4]
    (∀ m i, (m - x i) - popMean (fun j => m - x j) = y i - popMean y) ∧
      pairedDispersity x y = 1 ∧ pairedSpread x y = √8 ∧
      linkScore reflectionLengths 8 9 4 x y =
        edgeScore (variation (observationSpread reflectionLengths 8 9 4) (√8)) 1 := by
  intro x y
  have h (i : Fin 2) : popMean x - x i = y i - popMean y := by
    fin_cases i <;> norm_num [popMean, x, y, Fin.sum_univ_succ]
  have hζ : pairedDispersity x y = 1 := by
    unfold pairedDispersity
    rw [funext h, identical_sample]
  have hσ : pairedSpread x y = √8 := by
    norm_num [pairedSpread, popVar, popMean, x, y, Fin.sum_univ_succ]
  refine ⟨fun m i => (center_reflection x m i).trans (h i), hζ, hσ, ?_⟩
  change edgeScore (variation _ (pairedSpread x y)) (pairedDispersity x y) = _
  rw [hσ, hζ]

/-- A tied second-coordinate sample produces KS distance exactly one half: despite positive
sample variance the edge is rejected by the strict dispersity threshold. -/
theorem tied_coordinate :
    let x : Fin 2 → ℝ := ![5, 7]
    let y : Fin 2 → ℝ := ![5, 5]
    pairedSpread x y = √2 ∧ pairedDispersity x y = 1 / 2 ∧
      linkScore reflectionLengths 8 9 4 x y = 0 := by
  intro x y
  have h (t : ℝ) : |empCDF (fun i => popMean x - x i) t - empCDF (fun i => y i - popMean y) t| =
      if -1 ≤ t ∧ t < 1 then 1 / 2 else 0 := by
    simp only [empCDF_eq_sum_div, popMean, x, y, Fintype.card_fin, Fin.sum_univ_succ,
      Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero]
    by_cases a : -1 ≤ t <;> by_cases b : 0 ≤ t <;> by_cases c : 1 ≤ t <;>
      norm_num [a, b, c, lt_of_not_ge, not_lt.mpr, *] <;> linarith
  have hζ : pairedDispersity x y = 1 / 2 := by
    let δ := fun t => |empCDF (fun i => popMean x - x i) t - empCDF (fun i => y i - popMean y) t|
    have hu (t : ℝ) : δ t ≤ 1 / 2 := by dsimp [δ]; rw [h]; split <;> norm_num
    have hl := le_ciSup (f := δ) (show BddAbove _ from
      ⟨1 / 2, by rintro _ ⟨t, rfl⟩; exact hu t⟩) 0
    have h0 : δ 0 = 1 / 2 := by dsimp [δ]; rw [h]; norm_num
    change 1 - (⨆ t, δ t) = 1 / 2
    rw [h0] at hl
    linarith [ciSup_le hu]
  refine ⟨by norm_num [pairedSpread, popVar, popMean, x, y, Fin.sum_univ_succ], hζ, ?_⟩
  change edgeScore _ (pairedDispersity x y) = 0
  rw [hζ]
  norm_num [edgeScore]

/-- The raw-mean reading at reflection length 8 would give separated CDFs for the very pairs
whose shapes agree after correct centering. -/
theorem raw_mean_counterexample :
    let x : Fin 2 → ℝ := ![5, 7]
    let y : Fin 2 → ℝ := ![6, 4]
    dispersity (fun i => 8 - x i - popMean x) (fun i => y i - popMean y) = 0 ∧
      pairedDispersity x y = 1 := by
  intro x y
  have hx : (fun i => 8 - x i - popMean x) = (![-3, -5] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [x, popMean, Fin.sum_univ_succ]
  have hy : (fun i => y i - popMean y) = (![1, -1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> norm_num [y, popMean, Fin.sum_univ_succ]
  exact ⟨by rw [hx, hy]; exact separated_pairs, raw_pair_reflection.2.1⟩

/-- The complete score really can attain two. In a continuous model with two length-12 contigs
and read length one, choose two in-range pairs whose *computed* sample SD is the positive model
spread. This is a model witness, not an assertion that arbitrary matching shapes score two. -/
theorem attainable_score :
    let L : Lengths := ⟨1, 12, 12, by decide, by decide, by decide⟩
    ∃ x y : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 11 ∧ y i ∈ Set.Icc (1 : ℝ) 12) ∧
      pairedSpread x y = observationSpread L 8 9 4 ∧ linkScore L 8 9 4 x y = 2 := by
  intro L
  let s := observationSpread L 8 9 4
  let Q := weightedGaussianObservation (placementMeasure L) 8 9 4
  have hs : 0 < s := model_spread_pos _ _ _ _
  have hab : ∀ᵐ x ∂Q, x ∈ Set.Icc L.a L.e := by
    apply ((tilted_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)).ae_le
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Set.Ioc_subset_Icc_self hx
  have hvar := variance_le_sq_of_bounded (X := (id : ℝ → ℝ)) (μ := Q) hab measurable_id.aemeasurable
  have hs2 : s ^ 2 = Var[id; Q] := Real.sq_sqrt (variance_nonneg _ _)
  norm_num [L, Lengths.a, Lengths.e] at hvar
  let h := s / √8
  have hpos : 0 < h := div_pos hs (by positivity)
  have hsq : 8 * h ^ 2 = s ^ 2 := by
    dsimp [h]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; ring
  have hsmall : h ≤ 5 := by nlinarith
  let x : Fin 2 → ℝ := ![5 - h, 5 + h]
  let y : Fin 2 → ℝ := ![6 + h, 6 - h]
  have means : popMean x = 5 ∧ popMean y = 6 := by
    constructor <;> norm_num [popMean, x, y, Fin.sum_univ_succ]
  have obs : pairedSpread x y = s := by
    have sq : popVar (fun i => y i - x i) = s ^ 2 := by
      norm_num [popVar, popMean, x, y, Fin.sum_univ_succ]
      linarith only [hsq]
    rw [pairedSpread, ite_eq_left (by decide : 2 ≤ 2), sq, Real.sqrt_sq hs.le]
  have shape : pairedDispersity x y = 1 := by
    have eq : (fun i => popMean x - x i) = fun i => y i - popMean y := by
      rw [means.1, means.2]
      ext i; fin_cases i <;> simp [x, y]
    rw [pairedDispersity, eq, identical_sample]
  refine ⟨x, y, ?_, obs, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, y, Set.mem_Icc] <;>
      repeat' apply And.intro
    all_goals linarith
  · change edgeScore (variation s (pairedSpread x y)) (pairedDispersity x y) = 2
    rw [obs, shape]
    norm_num [variation, hs, div_self hs.ne', edgeScore]

/-- The sign in the gap derivative is opposite to the Gaussian observation coordinate. With
point placement 7 and (μ,v,d)=(11,4,8), `g′ = −g` and the mean formula returns 7. -/
theorem point_gap_chain :
    let g := shiftedGaussianMass (Measure.dirac 7) 11 4
    deriv g 8 = -g 8 ∧ 11 - 8 - 4 * deriv g 8 / g 8 = 7 := by
  intro g
  have hd : deriv g 8 = -g 8 := by
    rw [(hasDerivAt_shiftedGaussianMass _ _ _ _).deriv, integral_dirac]
    dsimp [g, shiftedGaussianMass, gaussianMixtureDensity]
    rw [integral_dirac, gaussianPDFReal_reflected_location]
    norm_num
  refine ⟨hd, ?_⟩
  have hm := integral_weightedGaussianObservation_id (Measure.dirac 7) 11 4 8
  change (∫ x, x ∂gaussianLocationPosterior (Measure.dirac 7) 4 (11 - 8)) =
    11 - 8 - 4 * deriv g 8 / g 8 at hm
  rw [← hm, integral_gaussianLocationPosterior_id]
  simp [gaussianPosteriorMean, gaussianMixtureDensity,
    (gaussianPDFReal_pos _ 4 _ (by norm_num)).ne']

end DomainsTest.Biology.ComputationalBiology.ScaffoldEdgeScore
