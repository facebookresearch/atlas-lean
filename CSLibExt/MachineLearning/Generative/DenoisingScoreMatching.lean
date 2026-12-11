/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # The denoising score matching objective -/

@[expose] public section

namespace Cslib.MachineLearning.ScoreDiffusion

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Denoising score matching objective.** In dimension `d > 0`, let `q₀` be the clean data
law, and let the Markov kernel `κ` at noise level `σ > 0` have strictly positive `C¹`
conditional density `q σ x` in its corrupted variable. The joint law of clean and corrupted
observations is `q₀ ⊗ₘ κ`. For a measurable model score `s`, the objective is one half of
the expected squared Euclidean distance between `s` at the corrupted observation and
`logDensityScore (q σ x)` there. The gradient is taken only in the corrupted variable;
no derivatives of `s` are used. The nonnegative expectation may be infinite. The clean
law need not have a density. The underscored arguments record the setting; the integral
itself needs only the joint law, the conditional density, and `s`.

Source: P. Vincent, "A Connection Between Score Matching and Denoising Autoencoders",
Neural Computation 23(7) (2011), 1661–1674, §4.2, Eq. (4.3),
<https://doi.org/10.1162/NECO_a_00142>.
The source takes `q₀` to be the empirical distribution of a training sample and `q σ x` the
isotropic Gaussian density of variance `σ²` (notation table, p. 1663), and notes that its
equivalence proof needs only that `log q_σ(x̃ | x)` be differentiable in `x̃` (p. 1667); the
general clean law and the positivity and `C¹` conditions are this formulation's, as on the page.
The joint law is represented by the composition product; the expectation is taken in
`ℝ≥0∞` so that the definition does not require finite loss. -/
noncomputable def denoisingScoreMatchingObjective (_hd : 0 < d)
    (q₀ : Measure E) [_hq₀ : IsProbabilityMeasure q₀]
    (σ : ℝ) (_hσ : 0 < σ) (q : ℝ → E → E → ℝ)
    (κ : Kernel E E) [_hκprob : IsMarkovKernel κ]
    (_hκ : ∀ x, κ x = volume.withDensity (fun y => ENNReal.ofReal (q σ x y)))
    (_hpos : ∀ x y, 0 < q σ x y) (_hC1 : ∀ x, ContDiff ℝ 1 (q σ x))
    (s : E → E) (_hs : Measurable s) : ℝ≥0∞ :=
  (1 / 2) * ∫⁻ z, ENNReal.ofReal (‖s z.2 - logDensityScore (q σ z.1) z.2‖ ^ 2) ∂(q₀ ⊗ₘ κ)

end Cslib.MachineLearning.ScoreDiffusion
