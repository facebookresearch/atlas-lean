/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LinearGammaPoisson

/-! # Tests of the linearly decoded Gamma–Poisson model -/

-- This is a downstream test file; its fixtures and checks are intentionally private.
set_option linter.privateModule false

namespace Domains.Biology.Omics.LinearGammaPoisson.Tests

open ProbabilityTheory MeasureTheory Matrix

-- Two unequal logits with a normalizer of four, and unequal, nonintegral-allowed shapes.
private noncomputable def W : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 0 else 1
private noncomputable def z : Fin 1 → ℝ := fun _ => Real.log 3
private noncomputable def θ : Fin 2 → Shape :=
  ![⟨1 / 2, by norm_num⟩, ⟨3, by norm_num⟩]

private theorem proportions_two : proportions W z 0 = 1 / 4 ∧ proportions W z 1 = 3 / 4 := by
  norm_num [proportions_apply, Real.softmax, Matrix.mulVec_apply_eq_sum, W, z, Fin.sum_univ_two,
    Fin.sum_univ_one, Real.exp_log]

-- Shape 1/2 and mean 1/4 give rate 2; scale, rate and mean are all different here.
private theorem gamma_rate :
    (pairKernel (θ 0) (proportions W z 0, 4)).fst = gammaMeasure (1 / 2) 2 := by
  rw [proportions_two.1, pairKernel_fst _ (by norm_num)]
  norm_num [θ]

-- The Poisson layer sees the sampled intensity, not the normalized decoder output.
private theorem sampled_rate : observationKernel ((1/4, 4), 3/2) = poissonMeasure 6 := by
  rw [observationKernel_apply]
  norm_num

private theorem unequal_moments :
    (∫ y, (y 0 : ℝ) ∂conditionalCounts W θ z 4) = 1 ∧
      variance (fun y => (y 0 : ℝ)) (conditionalCounts W θ z 4) = 3 ∧
      (∫ y, (y 1 : ℝ) ∂conditionalCounts W θ z 4) = 3 ∧
      variance (fun y => (y 1 : ℝ)) (conditionalCounts W θ z 4) = 6 := by
  have h₀ := count_moments W θ z (s := 4) (by norm_num) 0
  have h₁ := count_moments W θ z (s := 4) (by norm_num) 1
  norm_num [proportions_two.1, proportions_two.2, θ] at h₀ h₁
  exact ⟨h₀.1, h₀.2, h₁⟩

-- A joint mass probes the product law, not only the separate means and variances.
private theorem zero_count_vector :
    conditionalCounts W θ z 4 {0} =
      ENNReal.ofReal (((1/2 : ℝ) / (1/2 + 1)) ^ (1/2 : ℝ)) *
        ENNReal.ofReal (((3 : ℝ) / (3 + 3)) ^ (3 : ℝ)) := by
  rw [conditionalCounts_eq_pi _ _ _ (by norm_num)]
  have (g : Fin 2) := isProbabilityMeasure_negBinomialMeasure (θ g).property
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (proportions_pos W z g).le)
  rw [Measure.pi_singleton, Fin.prod_univ_two]
  simp only [Pi.zero_apply, negBinomialMeasure_singleton, negBinomialReal_zero,
    proportions_two.1, proportions_two.2]
  norm_num [θ, Real.rpow_natCast]

-- An actual perturbation of a single row changes the decoder away from the origin.
private theorem noncommon_change : proportions W (fun _ => 1) ≠
    proportions (0 : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 1) := by
  intro h
  have hr := log_ratio W (fun _ => 1) 1 0
  rw [h, log_ratio] at hr
  norm_num [W, dotProduct, Fin.sum_univ_one] at hr

-- Translating *both* rows changes the matrix (by two in this coordinate), not the decoder.
private theorem common_shift :
    (fun i => W i + (fun _ => 2)) ≠ W ∧
      ∀ x, proportions (fun i => W i + (fun _ => 2)) x = proportions W x := by
  refine ⟨?_, proportions_shift W (fun _ => 2)⟩
  intro h
  have h₀ := congrFun (congrFun h 0) 0
  change W 0 0 + 2 = W 0 0 at h₀
  linarith

-- With a single output there is no free proportion, even for an arbitrary loading row.
private theorem single_output (A : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    proportions A x 0 = 1 := by simpa only [Fin.sum_univ_one] using sum_proportions A x

-- With zero log-variance, depth equals exp(a); the Gaussian coordinate prior is retained.
private theorem fixed_depth : (model W θ 0 0).fst =
    (Measure.pi (fun _ : Fin 1 => gaussianReal 0 1)).prod (Measure.dirac 1) := by
  calc
    _ = (Measure.pi (fun _ : Fin 1 => gaussianReal 0 1)).prod (logNormalMeasure 0 0) :=
      model_prior W θ 0 0 _
    _ = _ := by rw [logNormalMeasure_zero_var, Real.exp_zero]

-- With only one factor coordinate the logistic-normal alternative lives at the vertex 1.
private theorem simplex_vertex : ∀ᵐ x ∂(logisticNormal (Fin 1) : Measure (Fin 1 → ℝ)), x 0 = 1 := by
  filter_upwards [logisticNormal_simplex (Fin 1)] with x hx
  simpa only [Fin.sum_univ_one] using hx.2

end Domains.Biology.Omics.LinearGammaPoisson.Tests
