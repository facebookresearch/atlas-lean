/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CentredQuadraticStochasticOperator
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Tests for the centred quadratic stochastic operator

* With Dirac masses, `centredQSO δ₀ δ₁ δ₁` has the characteristic function of `δ₁`.
* The standard Gaussian law `N(0, 1)` is the weak limit of iterates of the operator with
  `G = N(0, 1/2)`, through `exists_tendsto_centredQSOIter_iff`.
* Negative witness: at `s = 0` both sides of the heavy-tail bound are `0`, so the strict
  inequality `‖1 - φ_G(0)‖ < C' |0| ^ (1 + ε)` fails for every `G`, `C'` and `ε > 0`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology

namespace MathlibExtTest.Probability.CentredQuadraticStochasticOperator

-- The Dirac mass at `x`, as a probability measure.
private noncomputable def δ (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

-- Dirac masses: the offspring of two parents with trait `1` and no perturbation has trait `1`.
example (s : ℝ) :
    charFun (centredQSO (δ 0) (δ 1) (δ 1) : Measure ℝ) s = charFun (δ 1 : Measure ℝ) s := by
  rw [charFun_centredQSO]
  change charFun (Measure.dirac (1 : ℝ)) _ * charFun (Measure.dirac (1 : ℝ)) _ *
    charFun (Measure.dirac (0 : ℝ)) s = charFun (Measure.dirac (1 : ℝ)) s
  simp only [charFun_dirac, ← Complex.exp_add, inner_zero_left, ofReal_zero, zero_mul, add_zero]
  congr 1
  simp only [RCLike.inner_apply, smul_eq_mul]
  push_cast
  ring

-- The standard Gaussian law is a weak limit of iterates, with `G = N(0, 1/2)`.
example : ∃ F G : ProbabilityMeasure ℝ,
    Tendsto (centredQSOIter G F) atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine (exists_tendsto_centredQSOIter_iff _).2
    ⟨⟨gaussianReal 0 (1 / 2), inferInstance⟩, fun s ↦ ?_⟩
  change charFun (gaussianReal 0 1) s =
    charFun (gaussianReal 0 1) ((2 : ℝ)⁻¹ • s) ^ 2 * charFun (gaussianReal 0 (1 / 2)) s
  rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul,
    ← Complex.exp_add, smul_eq_mul]
  congr 1
  push_cast
  ring

-- Negative witness: the strict heavy-tail bound fails at `s = 0`.
example (G : ProbabilityMeasure ℝ) (C' ε : ℝ) (hε : 0 < ε) :
    ¬ ‖1 - charFun (G : Measure ℝ) 0‖ < C' * |(0 : ℝ)| ^ (1 + ε) := by
  simp [Real.zero_rpow (by linarith : (1 + ε) ≠ 0)]

end MathlibExtTest.Probability.CentredQuadraticStochasticOperator
