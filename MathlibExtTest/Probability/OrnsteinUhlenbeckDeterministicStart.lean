/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrnsteinUhlenbeckDeterministicStart
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Tests for the deterministic-start Ornstein–Uhlenbeck process -/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ProbabilityTheory

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckDeterministicStart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- With nonzero noise, the initial value still has point mass at 3 and zero covariance.
example [IsProbabilityMeasure P] :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) t
    X 0 = (fun _ ↦ 3) ∧ HasLaw (X 0) (Measure.dirac 3) P ∧ Var[X 0; P] = 0 ∧
      ∀ t, cov[X 0, X t; P] = 0 := by
  intro X
  have h₀ : X 0 = fun _ ↦ 3 := by
    funext ω
    change ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) 0 = 3
    rw [ouPathSolution_eq_integration_by_parts]
    simp
  refine ⟨h₀, ?_, ?_, fun t ↦ ?_⟩
  · rw [h₀]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  · rw [h₀, ← covariance_self aemeasurable_const, covariance_const_left]
  · rw [h₀, covariance_const_left]

-- Without noise the solution is the homogeneous exponential, even on arbitrary driving paths.
-- In particular at time 1, the start 3 is shifted from the zero path by 3 * exp (-2).
example [IsProbabilityMeasure P] :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 0 3 (fun u ↦ B u.toNNReal ω) t
    let Y (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 0 0 (fun u ↦ B u.toNNReal ω) t
    (∀ ω, X 1 ω = exp (-2) * 3 + Y 1 ω) ∧
      HasLaw (X 1) (gaussianReal (exp (-2) * 3) 0) P ∧
      Var[X 1; P] = 0 ∧ cov[X 1, X 2; P] = 0 := by
  intro X Y
  have h₁ : X 1 = fun _ ↦ exp (-2) * 3 := by
    funext ω
    change ouPathSolution 2 0 3 (fun u ↦ B u.toNNReal ω) 1 = exp (-2) * 3
    rw [ouPathSolution_eq_integration_by_parts]
    simp
  have hY₁ (ω : Ω) : Y 1 ω = 0 := by
    change ouPathSolution 2 0 0 (fun u ↦ B u.toNNReal ω) 1 = 0
    rw [ouPathSolution_eq_integration_by_parts]
    simp
  refine ⟨fun ω ↦ by rw [h₁, hY₁, add_zero], ?_, ?_, ?_⟩
  · rw [h₁, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  · rw [h₁, ← covariance_self aemeasurable_const, covariance_const_left]
  · rw [h₁, covariance_const_left]

-- The public integration-by-parts formula gives the shift for this fixture, without unfolding
-- the path solution or using the deterministic-start theorem.
private theorem fixture_shift (t : ℝ≥0) :
    (fun ω ↦ ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) t) =
      fun ω ↦ exp (-2 * (t : ℝ)) * 3 + ouPathSolution 2 (-4) 0 (fun u ↦ B u.toNNReal ω) t := by
  funext ω
  rw [ouPathSolution_eq_integration_by_parts, ouPathSolution_eq_integration_by_parts]
  simp

-- Independently obtain the limiting variance from the centered law. The start does not affect
-- variance, and for rate 2 and noise -4 the limit is 16 / 4 = 4.
example (hB : IsBrownianReal B P) :
    Tendsto (fun t : ℝ≥0 ↦
      Var[fun ω ↦ ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) t; P]) atTop (𝓝 4) := by
  let Y (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 (-4) 0 (fun u ↦ B u.toNNReal ω) t
  have hY : IsOrnsteinUhlenbeckFromZero 2 (-4) Y P :=
    hB.isOrnsteinUhlenbeckFromZero_ouPathSolution (by norm_num) (-4)
  have : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  have hDecay : Tendsto (fun t : ℝ≥0 ↦ exp (-4 * t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ (-4 : ℝ) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    exact (Real.tendsto_exp_atBot.comp h).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hLimit : Tendsto (fun t : ℝ≥0 ↦ 4 * (1 - exp (-4 * t))) atTop (𝓝 4) := by
    simpa only [sub_zero, mul_one] using (hDecay.const_sub 1).const_mul 4
  refine hLimit.congr fun t ↦ ?_
  have hLaw := hY.hasLaw_eval t
  rw [fixture_shift t, variance_const_add hLaw.aemeasurable.aestronglyMeasurable, hLaw.variance_eq,
    variance_id_gaussianReal]
  norm_num

-- Compute the law and covariance from the earlier independent-Gaussian-start theorem, taking
-- the auxiliary initial law to be a point mass at zero. Its covariance uses min(s,t), not |t-s|.
example (hB : IsBrownianReal B P) :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) t
    HasLaw (X 1) (gaussianReal (exp (-2) * 3) (4 * (1 - exp (-4))).toNNReal) P ∧
      cov[X 2, X 1; P] = 4 * (exp (-2) - exp (-6)) := by
  intro X
  let Y (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 (-4) 0 (fun u ↦ B u.toNNReal ω) t
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h₀ : HasLaw (fun _ : Ω ↦ (0 : ℝ)) (gaussianReal 0 0) P := by
    rw [gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  obtain ⟨hGaussian, hMean, hCov⟩ := hB.isGaussianProcess_ouPathSolution (θ := 2)
    (by norm_num) (-4) h₀ (indepFun_const_left _ _)
  have hG (t : ℝ≥0) : HasGaussianLaw (Y t) P := hGaussian.hasGaussianLaw_eval t
  have hDiag : cov[Y 1, Y 1; P] = 4 * (1 - exp (-4)) := by
    have h : cov[Y 1, Y 1; P] = exp (-4) * (16 * ((exp 4 - 1) / 4)) := by
      have h' := hCov 1 1
      norm_num [Y] at h' ⊢
      exact h'
    have hCancel : exp (-4) * exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    rw [h]
    linear_combination 4 * hCancel
  have hOffDiag : cov[Y 2, Y 1; P] = 4 * (exp (-2) - exp (-6)) := by
    have h : cov[Y 2, Y 1; P] = exp (-6) * (16 * ((exp 4 - 1) / 4)) := by
      have h' := hCov 2 1
      norm_num [Y, min_def] at h' ⊢
      exact h'
    have hCancel : exp (-6) * exp 4 = exp (-2) := by rw [← Real.exp_add]; norm_num
    rw [h]
    linear_combination 4 * hCancel
  have hCentered : HasLaw (Y 1) (gaussianReal 0 (4 * (1 - exp (-4))).toNNReal) P := by
    refine ⟨(hG 1).aemeasurable, ?_⟩
    rw [(hG 1).map_eq_gaussianReal, ← covariance_self (hG 1).aemeasurable, hDiag]
    rw [show P[Y 1] = (0 : ℝ) from hMean 1]
  have hShift (t : ℝ≥0) : X t = fun ω ↦ exp (-2 * (t : ℝ)) * 3 + Y t ω := fixture_shift t
  constructor
  · rw [hShift 1]
    simpa using gaussianReal_const_add hCentered (exp (-2) * 3)
  · rw [hShift 2, hShift 1, covariance_const_add_left (hG 2).integrable,
      covariance_const_add_right (hG 1).integrable, hOffDiag]

-- The public theorem's outputs must agree with the independent computations above, including
-- the reversed time order: at (2, 1), |1 - 2| = 1 and 1 + 2 = 3.
example (hB : IsBrownianReal B P) :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution 2 (-4) 3 (fun u ↦ B u.toNNReal ω) t
    (∀ ω, X 1 ω = exp (-2) * 3 + ouPathSolution 2 (-4) 0 (fun u ↦ B u.toNNReal ω) 1) ∧
      HasLaw (X 1) (gaussianReal (exp (-2) * 3) (4 * (1 - exp (-4))).toNNReal) P ∧
      Var[X 1; P] = 4 * (1 - exp (-4)) ∧
      cov[X 2, X 1; P] = 4 * (exp (-2) - exp (-6)) ∧
      Tendsto (fun t ↦ Var[X t; P]) atTop (𝓝 4) := by
  intro X
  obtain ⟨hShift, _, hLaw, hCov, _, hLimit⟩ :=
    hB.ouPathSolution_deterministic_start (θ := 2) (by norm_num) (-4) 3
  refine ⟨fun ω ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simpa [X] using hShift 1 ω
  · have h := (hLaw 1).1
    norm_num at h ⊢
    exact h
  · have h := (hLaw 1).2
    norm_num at h ⊢
    exact h
  · have h := hCov 2 1
    norm_num at h ⊢
    exact h
  · norm_num at hLimit ⊢
    exact hLimit

end MathlibExtTest.Probability.OrnsteinUhlenbeckDeterministicStart
