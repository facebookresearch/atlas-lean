/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.OrnsteinUhlenbeckEulerTransient

/-!
# Tests for the finite-step law of the Euler scheme for the Ornstein–Uhlenbeck process

* With no noise, the scheme has the point mass at $(1 - \theta h)^n y$ as its law.
* With reversion rate $1$, noise amplitude $\sqrt 2$ and step $1$, the variance is $2$ after the
  first step, as in the folder's introduction.
* With $\theta h = 2$ the mean alternates in sign and the variance is $n \sigma^2 h$, and the
  quotient formula for $\theta h \ne 2$ gives a wrong value there.
* For a Brownian driver, a positive reversion rate $\theta$ and a step $h \ge 0$, the variance
  error after one step is $\sigma^2 h - \sigma^2 (1 - e^{-2\theta h}) / (2\theta)$. If
  $\theta h \le 1$, the one-step factor $1 - \theta h$ is within $(\theta h)^2$ of $e^{-\theta h}$.
-/

open MeasureTheory Finset Real
open scoped NNReal

namespace ProbabilityTheory

-- No noise: the law is the point mass at `(1 - θ h) ^ n * y`, with no ambient probability instance.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y ΔW : ℕ → Ω → ℝ} {θ y : ℝ} {h : ℝ≥0} (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω = Y k ω - θ * h * Y k ω + 0 * ΔW k ω)
    (hΔW : ∀ k, HasLaw (ΔW k) (gaussianReal 0 h) P) (hind : iIndepFun ΔW P) (n : ℕ) :
    HasLaw (Y n) (Measure.dirac ((1 - θ * h) ^ n * y)) P := by
  simpa [gaussianReal_zero_var] using hasLaw_ouEuler hY₀ hY hΔW hind n

-- Reversion rate `1`, noise amplitude `√2`, step `1`: the variance is `2` from the first step on.
example (n : ℕ) (hn : 1 ≤ n) :
    √2 ^ 2 * ((1 : ℝ≥0) : ℝ) * ∑ j ∈ range n, (1 - 1 * ((1 : ℝ≥0) : ℝ)) ^ (2 * j) = 2 := by
  rw [(ouEuler_variance_of_ne_two (θ := 1) (h := 1) one_pos one_pos (by norm_num) √2 n).2.2.2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num

-- `θ h = 2`: the mean alternates in sign and the variance is `n σ² h`.
example (σ y : ℝ) (n : ℕ) :
    (1 - 2 * ((1 : ℝ≥0) : ℝ)) ^ n * y = (-1) ^ n * y ∧
      σ ^ 2 * ((1 : ℝ≥0) : ℝ) * ∑ j ∈ range n, (1 - 2 * ((1 : ℝ≥0) : ℝ)) ^ (2 * j) =
        n * σ ^ 2 * ((1 : ℝ≥0) : ℝ) := by
  obtain ⟨-, hm, hv, -⟩ := ouEuler_of_eq_two (θ := 2) (h := 1) (by norm_num) σ y n
  exact ⟨hm, hv⟩

-- Negative witness: at `θ h = 2` the quotient formula does not give the variance (`σ = 1`,
-- `h = 1`, one step: the variance is `1`, the quotient divides by zero).
example : (1 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) * ∑ j ∈ range 1, (1 - 2 * ((1 : ℝ≥0) : ℝ)) ^ (2 * j) ≠
    1 ^ 2 * (1 - (1 - 2 * ((1 : ℝ≥0) : ℝ)) ^ (2 * 1)) / (2 * (2 - 2 * ((1 : ℝ≥0) : ℝ))) := by
  norm_num

-- Driven by a Brownian motion, the variance error after one step.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ : ℝ} (hθ : 0 < θ) (σ y : ℝ) (h : ℝ≥0) {Y : ℕ → Ω → ℝ}
    (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω =
      Y k ω - θ * h * Y k ω + σ * (B ((k + 1) * h) ω - B (k * h) ω)) :
    Var[Y 1; P] - Var[fun ω ↦ ouPathSolution θ σ y (fun u ↦ B u.toNNReal ω) h; P] =
      σ ^ 2 * h - σ ^ 2 * (1 - exp (-2 * θ * h)) / (2 * θ) := by
  have h1 := ((hB.ouEuler_comparison hθ σ y h hY₀ hY).2.2.2.2.1 1).2
  simpa using h1

-- For `0 ≤ θ h ≤ 1`, the one-step factor `1 - θ h` is within `(θ h)²` of `e^{-θ h}`.
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ : ℝ} (hθ : 0 < θ) (σ y : ℝ) (h : ℝ≥0) {Y : ℕ → Ω → ℝ}
    (hY₀ : ∀ ω, Y 0 ω = y)
    (hY : ∀ k ω, Y (k + 1) ω =
      Y k ω - θ * h * Y k ω + σ * (B ((k + 1) * h) ω - B (k * h) ω)) (hle : θ * h ≤ 1) :
    |exp (-θ * h) - (1 - θ * h)| ≤ (θ * h) ^ 2 :=
  (hB.ouEuler_comparison hθ σ y h hY₀ hY).2.2.2.1 hle

end ProbabilityTheory
