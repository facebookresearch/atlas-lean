/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.InputOutput.SmallGain
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Module

open ControlTheory ContinuousLinearMap

private abbrev Signal := ℝ × ℝ
private abbrev Op := Signal →L[ℝ] Signal
private noncomputable abbrev scale := algebraMap ℝ Op

private noncomputable def first : Op := (fst ℝ ℝ ℝ).prod 0

-- At the early time only the first sample is visible.
private noncomputable def truncation : Bool → Op
  | false => first
  | true => 1

private lemma prefix_min (s t : Bool) : (truncation s).comp (truncation t) = truncation (min s t) := by
  apply ContinuousLinearMap.ext
  intro x
  cases s <;> cases t <;> rfl

private noncomputable abbrev causal :=
  prefixCausalSubalgebra truncation (fun t => by simpa only [min_self] using prefix_min t t)

private lemma norm_scale (a : ℝ) : ‖scale a‖ = |a| := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
  change |a| * ‖ContinuousLinearMap.id ℝ Signal‖ = |a|
  rw [ContinuousLinearMap.norm_id, mul_one]

private lemma hasSum_scale {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    HasSum (fun n : ℕ => (scale a) ^ n) (scale (1 - a)⁻¹) := by
  simpa only [← Algebra.algebraMap_eq_smul_one, map_pow] using
    HasSum.smul_const (hasSum_geometric_of_lt_one ha h) (1 : Op)

private lemma scalar_inverse_products {a b : ℝ} (h : (1 + a) * b = 1) :
    (1 + scale a) * scale b = 1 ∧ scale b * (1 + scale a) = 1 := by
  have h' := (mul_comm b (1 + a)).trans h
  have hadd : 1 + scale a = scale (1 + a) := by simp
  simp only [hadd, ← map_mul, h, h', map_one, and_self]

-- The nominal loop multiplies by 1/2, so its inverse multiplies by 2.
private lemma nominal_scalar_loop :
    HasSum (fun n : ℕ => (-(scale (-1 / 2) * 1)) ^ n) (scale 2) ∧
      (1 + scale (-1 / 2) * 1) * scale 2 = 1 ∧ scale 2 * (1 + scale (-1 / 2) * 1) = 1 ∧
      ‖scale 2‖ = (1 - ‖scale (-1 / 2)‖ * ‖(1 : Op)‖)⁻¹ := by
  obtain ⟨hl, hr⟩ := scalar_inverse_products (a := -1 / 2) (b := 2) (by norm_num)
  refine ⟨?_, by simpa only [mul_one] using hl, by simpa only [mul_one] using hr, ?_⟩
  · simpa only [mul_one, ← map_neg, neg_div, neg_neg, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num]
      using hasSum_scale (a := 1 / 2) (by norm_num) (by norm_num)
  · rw [← map_one scale, norm_scale, norm_scale, norm_scale]
    norm_num

-- Adding -1/4 to the plant makes the loop multiply by 1/4. The perturbation
-- bound is attained: the inverse has norm 4, not the nominal bound 2.
private lemma perturbed_scalar_loop :
    HasSum (fun n : ℕ => (-((scale (-1 / 2) + scale (-1 / 4)) * 1)) ^ n) (scale 4) ∧
      (1 + (scale (-1 / 2) + scale (-1 / 4)) * 1) * scale 4 = 1 ∧
      scale 4 * (1 + (scale (-1 / 2) + scale (-1 / 4)) * 1) = 1 ∧
      ‖scale 4‖ = (1 - (‖scale (-1 / 2)‖ + ‖scale (-1 / 4)‖) * ‖(1 : Op)‖)⁻¹ := by
  have hsum : scale (-1 / 2) + scale (-1 / 4) = scale (-3 / 4) := by
    rw [← map_add]
    congr 1
    norm_num
  obtain ⟨hl, hr⟩ := scalar_inverse_products (a := -3 / 4) (b := 4) (by norm_num)
  refine ⟨?_, by simpa only [mul_one, hsum] using hl, by simpa only [mul_one, hsum] using hr, ?_⟩
  · rw [mul_one, hsum]
    simpa only [← map_neg, neg_div, neg_neg, show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num]
      using hasSum_scale (a := 3 / 4) (by norm_num) (by norm_num)
  · rw [← map_one scale, norm_scale, norm_scale, norm_scale, norm_scale]
    norm_num

-- Independently check that the nontrivial filtration's closed carrier contains
-- the limit of the nominal partial sums, using its subalgebra operations.
example : scale 2 ∈ causal := by
  have hsum : HasSum (fun n : ℕ => (scale (1 / 2)) ^ n) (scale 2) := by
    convert hasSum_scale (a := 1 / 2) (by norm_num) (by norm_num) using 1
    norm_num
  exact (isClosed_prefixCausalCarrier truncation _).mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ => causal.sum_mem fun i _ =>
      causal.pow_mem (causal.algebraMap_mem (1 / 2)) i)

private noncomputable def coupling : Op := (0 : Signal →L[ℝ] ℝ).prod ((1 / 2 : ℝ) • fst ℝ ℝ ℝ)
private noncomputable def errorMap : Op := (fst ℝ ℝ ℝ).prod (snd ℝ ℝ ℝ - (1 / 2 : ℝ) • fst ℝ ℝ ℝ)

-- With G(x₀,x₁)=(x₀,0) and K(x₀,x₁)=(0,x₀/2), GK is zero but KG is not.
-- Check the truncation equations by hand for both factors and both feedback maps.
example (t : Bool) (x : Signal) :
    truncation t (first x) = truncation t (first (truncation t x)) ∧
    truncation t (coupling x) = truncation t (coupling (truncation t x)) ∧
    truncation t (errorMap x) = truncation t (errorMap (truncation t x)) ∧
    truncation t ((first * errorMap) x) = truncation t ((first * errorMap) (truncation t x)) := by
  cases t <;> simp [truncation, first, coupling, errorMap, mul_apply_eq_comp]

example : first * coupling = 0 ∧ (coupling * first) (2, 3) = (0, 1) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    simp [first, coupling, mul_apply_eq_comp]
  · simp [first, coupling, mul_apply_eq_comp]

private lemma two_sample_norm_bounds : ‖first‖ ≤ 1 ∧ ‖coupling‖ ≤ 1 / 2 := by
  constructor
  · simp [first, Prod.norm_def]
  · norm_num [coupling, Prod.norm_def, norm_smul, Real.norm_eq_abs]

private lemma feedback_small_gain : ‖first‖ * ‖coupling‖ < 1 := by
  obtain ⟨hg, hk⟩ := two_sample_norm_bounds
  exact (mul_le_mul hg hk (norm_nonneg _) zero_le_one).trans_lt (by norm_num)

-- Compute the two loop equations independently. The nominal loop is the identity;
-- the perturbed loop adds one quarter of the delay, adding x₀/8 to x₁.
private lemma nominal_loop_at_probe : (1 + first * coupling) (2, 3) = (2, 3) := by
  norm_num [first, coupling, mul_apply_eq_comp]

private lemma perturbed_loop_at_probe :
    (1 + (first + scale (1 / 4)) * coupling) (2, 11 / 4) = (2, 3) := by
  norm_num [first, coupling, mul_apply_eq_comp]

-- Apply the theorem's left-inverse identity to the independently computed input.
-- Reversing the nominal product would give (2,2) rather than (2,3).
example (hG : first ∈ causal) (hK : coupling ∈ causal) :
    Ring.inverse (1 + first * coupling) (2, 3) = (2, 3) := by
  have h := (small_gain_inverse truncation prefix_min).2.1 _ _ hG hK feedback_small_gain
  simpa only [mul_apply_eq_comp, one_apply_eq_self, nominal_loop_at_probe] using
    DFunLike.congr_fun h.2.2.2.1 ((2, 3) : Signal)

-- Reversing the perturbed product would give (2,7/4) rather than (2,11/4).
example (hG : first ∈ causal) (hK : coupling ∈ causal) :
    Ring.inverse (1 + (first + scale (1 / 4)) * coupling) (2, 3) = (2, 11 / 4) := by
  obtain ⟨hg, hk⟩ := two_sample_norm_bounds
  have hGΔ : ‖first‖ + ‖scale (1 / 4)‖ ≤ 5 / 4 :=
    (add_le_add hg (le_refl _)).trans_eq (by norm_num [norm_scale])
  have hgain : (‖first‖ + ‖scale (1 / 4)‖) * ‖coupling‖ < 1 :=
    (mul_le_mul hGΔ hk (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have h := (small_gain_inverse truncation prefix_min).2.2.1 _ _ _ hG hK
    (causal.algebraMap_mem (1 / 4)) hgain
  simpa only [mul_apply_eq_comp, one_apply_eq_self, perturbed_loop_at_probe] using
    DFunLike.congr_fun h.2.2.2.1 ((2, 11 / 4) : Signal)

-- Direct substitution at r=(2,3): the error is (2,2) and the output is (2,0).
-- Swapping the product in the inverse would give (2,3); reversing the output
-- composition would give (2,-1).
private lemma feedback_values : errorMap (2, 3) = (2, 2) ∧ (first * errorMap) (2, 3) = (2, 0) ∧
    ((2, 2) : Signal) = (2, 3) - coupling (2, 0) ∧ first (2, 2) = (2, 0) ∧
    (errorMap * first) (2, 3) = (2, -1) := by
  norm_num [first, coupling, errorMap, mul_apply_eq_comp]

-- Check which product the public feedback API uses, taking the factors'
-- subalgebra membership as hypotheses so the test does not unfold the carrier.
example (hG : first ∈ causal) (hK : coupling ∈ causal) :
    let E := Ring.inverse (1 + coupling * first)
    E (2, 3) = (2, 2) ∧ (first * E) (2, 3) = (2, 0) := by
  have h := (small_gain_inverse truncation prefix_min).2.2.2 _ _ hG hK feedback_small_gain
  have hr := (h.2.2 (2, 3) (2, 2) (2, 0)).mp ⟨feedback_values.2.2.1, feedback_values.2.2.2.1.symm⟩
  exact ⟨hr.1.symm, hr.2.symm⟩

-- At the strict boundary the loop can be zero, so it need not have an inverse.
example : ‖scale (-1)‖ * ‖(1 : Op)‖ = 1 ∧ ¬ IsUnit (1 + scale (-1) * 1) := by
  constructor
  · rw [← map_one scale, norm_scale, norm_scale]
    norm_num
  · simp [map_neg]

-- Compare the public theorem's nominal and perturbed inverses and norm bounds
-- with the independently computed scalar sums and norms.
example :
    let S := Ring.inverse (1 + scale (-1 / 2) * 1)
    let Sδ := Ring.inverse (1 + (scale (-1 / 2) + scale (-1 / 4)) * 1)
    S = scale 2 ∧ Sδ = scale 4 ∧ ‖S‖ ≤ 2 ∧ ‖Sδ‖ ≤ 4 := by
  intro S Sδ
  have h₁ : ‖(1 : Op)‖ = 1 := by simp
  have hg : ‖scale (-1 / 2)‖ * ‖(1 : Op)‖ < 1 := by
    rw [norm_scale, h₁]
    norm_num
  have hδ : (‖scale (-1 / 2)‖ + ‖scale (-1 / 4)‖) * ‖(1 : Op)‖ < 1 := by
    rw [norm_scale, norm_scale, h₁]
    norm_num
  have h := small_gain_inverse truncation prefix_min
  have hG := causal.algebraMap_mem (-1 / 2)
  have hΔ := causal.algebraMap_mem (-1 / 4)
  have hNom := h.2.1 _ _ hG causal.one_mem hg
  have hPert := h.2.2.1 _ _ _ hG causal.one_mem hΔ hδ
  have hNomBound : ‖S‖ ≤ (1 - ‖scale (-1 / 2)‖ * ‖(1 : Op)‖)⁻¹ := hNom.2.2.2.2
  have hPertBound : ‖Sδ‖ ≤ (1 - (‖scale (-1 / 2)‖ + ‖scale (-1 / 4)‖) * ‖(1 : Op)‖)⁻¹ :=
    hPert.2.2.2.2
  refine ⟨hNom.1.unique nominal_scalar_loop.1, hPert.1.unique perturbed_scalar_loop.1, ?_, ?_⟩
  · rw [← nominal_scalar_loop.2.2.2] at hNomBound
    simpa [norm_scale] using hNomBound
  · rw [← perturbed_scalar_loop.2.2.2] at hPertBound
    simpa [norm_scale] using hPertBound

-- Client: zero plant on a two-time filtration, with identity feedback. The
-- reference is unchanged and the output is zero.
example (r : Signal) :
    let E := Ring.inverse (1 + (1 : Op) * 0)
    E ∈ causal ∧ E r = r ∧ ((0 : Op) * E) r = 0 := by
  have h := (small_gain_inverse truncation prefix_min).2.2.2
    (0 : Op) 1 causal.zero_mem causal.one_mem (by simp)
  have hr := (h.2.2 r r 0).mp (by simp)
  exact ⟨h.1, hr.1.symm, hr.2.symm⟩
