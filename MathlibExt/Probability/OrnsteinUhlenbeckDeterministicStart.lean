/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckSDE
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Ornstein–Uhlenbeck process from a deterministic start

For real Brownian motion, a positive rate, and any real noise amplitude and deterministic start,
the pathwise Langevin solution is the sum of the zero-start solution and the exponentially decaying
initial value. Translating by this deterministic term changes the one-time Gaussian mean but not
the covariance or variance.

## References

* Miranda Holmes-Cerfon, *Applied Stochastic Analysis*, Spring 2022, Lecture 8:
  Stochastic Differential Equations, Example 8.3, pp. 5–6, Equation (4) and the mean and covariance
  calculations, https://personal.math.ubc.ca/~holmescerfon/teaching/asa22/handout-Lecture8_2022.pdf.
-/

public section

open MeasureTheory Filter Topology Real
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- **Ornstein–Uhlenbeck process from a deterministic start.** Let `B` be real Brownian motion
under `P`, `θ > 0`, and `σ` and `x₀` arbitrary reals. Extend each driving path to negative times
by `B 0`. At every nonnegative time and on every path, the Langevin solution `X` from `x₀` equals
`e^{-θt} x₀ + Y t`, where the solution `Y` from zero is a zero-start Ornstein–Uhlenbeck process.
The law of `X t` is Gaussian with mean `e^{-θt} x₀` and real variance
`v(t) = (σ² / (2θ)) (1 - e^{-2θt})`. The nonnegative `v(t)` is passed to `gaussianReal` via
`Real.toNNReal`; variance zero gives a point mass (`gaussianReal_zero_var`). For nonnegative
`s, t`, the covariance is `(σ² / (2θ)) (e^{-θ|t-s|} - e^{-θ(s+t)})`. The variance is zero at
`t = 0` and tends to `σ² / (2θ)` at infinity. This is the deterministic-start case of
Holmes-Cerfon, Lecture 8, Example 8.3, Equation (4) and the subsequent moment calculation. -/
theorem IsBrownianReal.ouPathSolution_deterministic_start {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {θ : ℝ} (hθ : 0 < θ)
    (σ x₀ : ℝ) :
    let X (t : ℝ≥0) (ω : Ω) := ouPathSolution θ σ x₀ (fun u ↦ B u.toNNReal ω) t
    let Y (t : ℝ≥0) (ω : Ω) := ouPathSolution θ σ 0 (fun u ↦ B u.toNNReal ω) t
    let v (t : ℝ≥0) := σ ^ 2 / (2 * θ) * (1 - exp (-2 * θ * t))
    (∀ t ω, X t ω = exp (-θ * t) * x₀ + Y t ω) ∧
      IsOrnsteinUhlenbeckFromZero θ σ Y P ∧
      (∀ t, HasLaw (X t) (gaussianReal (exp (-θ * t) * x₀) (v t).toNNReal) P ∧
        Var[X t; P] = v t) ∧
      (∀ s t, cov[X s, X t; P] =
        σ ^ 2 / (2 * θ) * (exp (-θ * |(t : ℝ) - s|) - exp (-θ * ((s : ℝ) + t)))) ∧
      Var[X 0; P] = 0 ∧ Tendsto (fun t ↦ Var[X t; P]) atTop (𝓝 (σ ^ 2 / (2 * θ))) := by
  intro X Y v
  have hShift (t : ℝ≥0) : X t = fun ω ↦ exp (-θ * t) * x₀ + Y t ω := by
    funext ω
    simp [X, Y, ouPathSolution]
  have hY : IsOrnsteinUhlenbeckFromZero θ σ Y P :=
    hB.isOrnsteinUhlenbeckFromZero_ouPathSolution hθ σ
  have hLaw (t : ℝ≥0) : HasLaw (X t) (gaussianReal (exp (-θ * t) * x₀) (v t).toNNReal) P := by
    rw [hShift t]
    simpa only [zero_add] using gaussianReal_const_add (hY.hasLaw_eval t) (exp (-θ * t) * x₀)
  have : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  have hInt (t : ℝ≥0) : Integrable (Y t) P :=
    (hY.isGaussianProcess.hasGaussianLaw_eval t).integrable
  have hCov (s t : ℝ≥0) : cov[X s, X t; P] = ouCovariance θ σ s t := by
    rw [hShift s, hShift t, covariance_const_add_left (hInt s), covariance_const_add_right (hInt t),
      hY.covariance_eval]
  have hVar (t : ℝ≥0) : Var[X t; P] = v t := by
    rw [← covariance_self (hLaw t).aemeasurable, hCov, ouCovariance_self]
  refine ⟨fun t ω ↦ congrFun (hShift t) ω, hY, fun t ↦ ⟨hLaw t, hVar t⟩, ?_, ?_, ?_⟩
  · intro s t
    simpa only [ouCovariance, add_comm (t : ℝ) s] using hCov s t
  · simp [hVar, v]
  · have hLimit := hY.tendsto_covariance_add 0 0
    simp only [zero_add, ouStationaryCovariance_self] at hLimit
    refine hLimit.congr fun t ↦ ?_
    rw [← covariance_self (hLaw t).aemeasurable, hCov, hY.covariance_eval]

end ProbabilityTheory
