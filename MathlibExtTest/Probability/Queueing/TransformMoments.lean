/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.TransformMoments
import Mathlib.Probability.Distributions.Geometric

/-! # Infinite mean at both transform endpoints -/

open Filter MeasureTheory ProbabilityTheory MathlibExt.Probability
open WantedExt.Probability.QueueingTransformMomentsWanted
open scoped ENNReal NNReal Topology

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
local notation "P" => geometricMeasure half
private abbrev size (j : ℕ) := 2 ^ j

-- Each atom of 2^J contributes exactly 1/2 to its first moment.
private lemma infinite_mean : (∫⁻ j, (size j : ℝ≥0∞) ∂P) = ⊤ := by
  have hp : half ≠ 0 := by intro h; have he := congrArg Subtype.val h; norm_num [half] at he
  have he (j : ℕ) : (size j : ℝ≥0∞) * P {j} = ENNReal.ofReal (1 / 2) := by
    rw [geometricMeasure_singleton hp, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change ((2 ^ j : ℕ) : ℝ) * ((1 - 1 / 2) ^ j * (1 / 2)) = 1 / 2
    push_cast
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [lintegral_countable']; simp_rw [he]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)

example :
    Tendsto (fun s : ℝ ↦ ((deriv (pgf size P) s : ℝ) : EReal)) (𝓝[<] 1) (𝓝 ⊤) ∧
    Tendsto (fun s ↦ ((-deriv (fun u ↦ mgf (fun j ↦ (size j : ℝ)) P (-u)) s : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ⊤) := by
  have h := queueing_transform_moment_limits (Ω := ℕ)
  refine ⟨?_, ?_⟩
  · simpa only [iteratedDeriv_one, Nat.descFactorial_one, infinite_mean, EReal.coe_ennreal_top]
      using (h.1 P size .of_discrete 1).2
  · have hh := (h.2.1 P (fun j ↦ (size j : ℝ)) .of_discrete
      (ae_of_all _ fun j ↦ Nat.cast_nonneg _) 1).2
    simpa only [iteratedDeriv_one, pow_one, neg_one_mul, ENNReal.ofReal_natCast, infinite_mean,
      EReal.coe_ennreal_top] using hh

-- At z = -1 a mixture of odd and even point masses tests the signs and both mixture weights.
example :
    pgf id ((ENNReal.ofReal (1 / 3)) • Measure.dirac (1 : ℕ) +
      (ENNReal.ofReal (2 / 3)) • Measure.dirac 4) (-1) = 1 / 3 := by
  let q : ℝ≥0 := ⟨1 / 3, by norm_num⟩
  have hval : (q : ℝ) = 1 / 3 := rfl
  have hle : q ≤ 1 := by change (1 / 3 : ℝ) ≤ 1; norm_num
  have h := (queueing_transform_moment_limits (Ω := ℕ)).2.2 (Measure.dirac 1) (Measure.dirac 4)
    id measurable_id q (-1) hle (by norm_num)
  have hq : (q : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := ENNReal.coe_nnreal_eq q
  have hr : ((1 - q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.coe_nnreal_eq]; congr 1; rw [NNReal.coe_sub hle, hval]; norm_num
  dsimp only at h; rw [← hq, ← hr, h, pgf_def, pgf_def, integral_dirac, integral_dirac]
  rw [NNReal.coe_sub hle, hval]; norm_num
