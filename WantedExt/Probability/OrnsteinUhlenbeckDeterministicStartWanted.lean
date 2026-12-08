/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import MathlibExt.Probability.OrnsteinUhlenbeckSDE

public section

open MeasureTheory Filter Topology Real
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- For real Brownian motion `B`, positive rate `θ`, and arbitrary real `σ` and deterministic
start `x₀`, the pathwise Langevin solution `X` is `exp (-θ * t) * x₀ + Y t`, where `Y` is the
zero-start Ornstein–Uhlenbeck solution. Each `X t` is Gaussian with mean `exp (-θ * t) * x₀`
and variance `v t = σ² / (2θ) * (1 - exp (-2θt))`. Its covariance is `ouCovariance θ σ s t`,
namely `σ² / (2θ) * (exp (-θ|t-s|) - exp (-θ(s+t)))`. The variance is zero at time zero and
tends to `σ² / (2θ)` as time tends to infinity. All times are nonnegative; the driving path
is extended by `B 0` to negative times. `Real.toNNReal` supplies the nonnegative variance
parameter of `gaussianReal`, while the real variance is stated separately.

Source: M. Holmes-Cerfon, *Applied Stochastic Analysis*, Spring 2022, Lecture 8,
Example 8.3, Equation (4) and the subsequent mean and covariance computation:
https://personal.math.ubc.ca/~holmescerfon/teaching/asa22/handout-Lecture8_2022.pdf. -/
theorem_wanted ouPathSolution_deterministic_start {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ : ℝ} (hθ : 0 < θ)
    (σ x₀ : ℝ) :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution θ σ x₀ (fun u ↦ B u.toNNReal ω) t
    let Y (t : ℝ≥0) (ω : Ω) := ouPathSolution θ σ 0 (fun u ↦ B u.toNNReal ω) t
    let v (t : ℝ≥0) := σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * t))
    (∀ (t : ℝ≥0) (ω : Ω), X t ω = exp (-θ * t) * x₀ + Y t ω) ∧
      IsOrnsteinUhlenbeckFromZero θ σ Y P ∧
      (∀ t : ℝ≥0,
        HasLaw (X t) (gaussianReal (exp (-θ * t) * x₀) (v t).toNNReal) P ∧
          Var[X t; P] = v t) ∧
      (∀ s t : ℝ≥0, cov[X s, X t; P] = ouCovariance θ σ s t) ∧
      Var[X 0; P] = 0 ∧
      Tendsto (fun t : ℝ≥0 ↦ Var[X t; P]) atTop (𝓝 (σ ^ 2 / (2 * θ)))

end ProbabilityTheory
