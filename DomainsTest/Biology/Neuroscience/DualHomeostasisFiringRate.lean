/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DualHomeostasisFiringRate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # Tests for characteristic firing-rate moments -/

@[expose] public section

open Domains.Biology.Neuroscience.DualHomeostasis MeasureTheory ProbabilityTheory

-- Linear intrinsic feedback at 4 and quadratic scaling feedback at 5 select variance 9.
-- The equivalence applies to any square-integrable firing rate, not just a Gaussian one.
private theorem linear_quadratic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ} (hR : MemLp R 2 P) :
    4 - (∫ ω, R ω ∂P) = 0 ∧ 25 - (∫ ω, R ω ^ 2 ∂P) = 0 ↔
      (∫ ω, R ω ∂P) = 4 ∧ variance R P = 9 := by
  have h₁ : iteratedDeriv 2 (id : ℝ → ℝ) = fun _ => 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id']; simp
  have hs : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    ext x; simp
  have h₂ : iteratedDeriv 2 (fun x : ℝ => x ^ 2) = fun _ => 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hs, deriv_const_mul_id']
  have hf : relativeCurvature (id : ℝ → ℝ) 4 = 0 := by simp [relativeCurvature, h₁]
  have hg : relativeCurvature (fun x : ℝ => x ^ 2) 5 = 1 / 5 := by
    norm_num [relativeCurvature, h₂, hs]
  have h := averaged_fixedPoint_iff hR (f := id) (g := fun x : ℝ => x ^ 2)
    contDiff_id (contDiff_id.pow 2) 4 5 (by simp) (by norm_num [hs])
    (by simp [h₁]) (by simp [h₂]) (by norm_num [hf, hg]) (by norm_num [hf, hg])
  norm_num [hf, hg, characteristicMean, characteristicVariance, couplingRatio] at h
  exact h

-- A realizable positive-variance fixed point: the two rates 1 and 7 have equal probability.
example : variance (id : ℝ → ℝ)
    (bernoulliMeasure 1 7 ⟨1 / 2, by constructor <;> norm_num⟩) = 9 := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have hR : MemLp (id : ℝ → ℝ) 2 (bernoulliMeasure 1 7 p) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_bernoulliMeasure _ _ _ _)
  apply ((linear_quadratic hR).mp ?_).2
  norm_num [integral_bernoulliMeasure, p, smul_eq_mul]

-- Two nonzero curvatures select a positive variance; exchanging the feedbacks preserves it.
example : characteristicMean 1 2 (1 / 4) (1 / 2) = 1 / 2 ∧
    characteristicVariance 1 (1 / 4) (1 / 2) = 15 / 4 ∧
    characteristicVariance (-1) (1 / 2) (1 / 4) = 15 / 4 := by
  norm_num [characteristicMean, characteristicVariance, couplingRatio]

-- With equal targets and distinct curvatures, only zero variance is selected.
example (a A B : ℝ) : characteristicMean a a A B = a ∧ characteristicVariance 0 A B = 0 := by
  simp [characteristicMean, characteristicVariance]

-- Reversing the ordering of the linear and quadratic targets can give an unrealizable variance.
example : characteristicVariance (-1) 0 (1 / 4) = -9 := by
  norm_num [characteristicVariance, couplingRatio]
