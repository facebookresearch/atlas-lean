/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import Domains.Biology.Neuroscience.WilsonCowanMoments

@[expose] public section

namespace WantedExt.Biology.CorrelatedEquilibriaSaddleWanted

open WantedExt.Biology.WilsonCowanStabilityWanted
open Filter Topology Polynomial
open scoped ContDiff

noncomputable section

/-- A one-population state in the mean and symmetric-correlation coordinates of `momentField`. -/
def state (ν Δ : ℝ) : MomentIndex 1 → ℝ
  | .inl _ => ν
  | .inr _ => Δ

/-- Nonlinear local asymptotic stability: an equilibrium is Lyapunov stable, all sufficiently
nearby initial states have forward solutions on `[0, ∞)`, and every such solution converges to
the equilibrium. The stability and attraction conditions quantify over all forward solutions. -/
def AsymptoticallyStable
    (F : (MomentIndex 1 → ℝ) → MomentIndex 1 → ℝ) (x : MomentIndex 1 → ℝ) : Prop :=
  F x = 0 ∧
  (∀ ε > 0, ∃ δ > 0, ∀ u : ℝ → MomentIndex 1 → ℝ,
    IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) → dist (u 0) x < δ →
      ∀ t, 0 ≤ t → dist (u t) x < ε) ∧
  ∃ r > 0,
    (∀ y : MomentIndex 1 → ℝ, dist y x < r →
      ∃ u : ℝ → MomentIndex 1 → ℝ,
        IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) ∧ u 0 = y) ∧
    (∀ u : ℝ → MomentIndex 1 → ℝ,
      IsIntegralCurveOn u (fun _ => F) (Set.Ici 0) → dist (u 0) x < r →
        Tendsto u atTop (𝓝 x))

/-- **Saddle structure of correlated equilibria in the one-population infinite-size moment
model.** For positive decay and a smooth gain, a fixed point with nonzero correlation requires
`w f'(s) = α`, hence `w ≠ 0`. On each mean-coordinate line satisfying this condition, nonzero
`f''(s)` determines exactly one correlation. The actual Fréchet Jacobian at a correlated fixed
point has determinant `-f''(s)^2 w^4 Δ`; positive correlation and nonzero `f''(s)` give real
eigenvalues of opposite sign, hence a saddle and exponential instability.

If `f''(s) = 0` on such a line, `α ν = f(s)` gives a whole line of fixed points, each with a zero
eigenvalue; otherwise there is no fixed point on that line. No acceptable fixed point (`ν ≥ 0`,
`Δ ≥ 0`) with `Δ > 0` is nonlinearly asymptotically stable or exponentially stable in the
source's spectral sense. This does not exclude Lyapunov stability. For example, with logistic
gain `f(s) = 1 / (1 + exp(-s))`, `α = 1`, `w = 4`, and `I = -2`, every `(1/2, Δ)` is a fixed
point with Jacobian `diag(-4Δ, 0)`; for `Δ > 0` these points are not asymptotically stable, and this
declaration does not state whether they are Lyapunov stable. With the same gain, decay and weight
but `I = 0`, the line `ν = 0` satisfies `w f'(0) = α` and `f''(0) = 0` but has mean velocity `1/2`,
so contains no fixed point.

If `f''(s) ≠ 0` at every input with `w f'(s) = α`, there is no nonconstant acceptable periodic
integral curve of positive period, and therefore no acceptable limit cycle. Smoothness is the
analytic hypothesis; Touboul and Ermentrout assume `f` sigmoidal (proof of Theorem 2), and no
sigmoid shape is imposed here. The model is exactly `momentField` specialized to one population; no
unproved prerequisite stability result is assumed. Nonlinear asymptotic stability is distinguished
from the spectral `EquilibriumStable`.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
Theorem 2 and its proof; https://doi.org/10.1007/s10827-011-0320-5,
preprint https://arxiv.org/abs/1008.2839. -/
public theorem_wanted correlated_equilibria_saddle_structure
    (α w I : ℝ) (f : ℝ → ℝ) (hα : 0 < α) (hf : ContDiff ℝ ∞ f) :
    let G := momentField 1 (fun _ _ => w) (fun _ => α) (fun _ => I) (fun _ => f)
    let μ : MomentIndex 1 := .inl 0
    let κ : MomentIndex 1 := .inr ⟨(0, 0), le_rfl⟩
    let f₂ := deriv (deriv f)
    let f₃ := deriv f₂
    (∀ ν Δ : ℝ,
      input 1 (fun _ _ => w) (fun _ => I) (state ν Δ ∘ Sum.inl) 0 = w * ν + I ∧
      G (state ν Δ) μ = -α * ν + f (w * ν + I) +
        (1 / 2 : ℝ) * f₂ (w * ν + I) * w ^ 2 * Δ ∧
      G (state ν Δ) κ = 2 * (-α + w * deriv f (w * ν + I)) * Δ) ∧
    (∀ ν Δ : ℝ, G (state ν Δ) = 0 → Δ ≠ 0 →
      let s := w * ν + I
      let J := jacobian G (state ν Δ)
      w * deriv f s = α ∧ w ≠ 0 ∧
      J μ μ = (1 / 2 : ℝ) * f₃ s * w ^ 3 * Δ ∧
      J μ κ = (1 / 2 : ℝ) * f₂ s * w ^ 2 ∧
      J κ μ = 2 * f₂ s * w ^ 2 * Δ ∧ J κ κ = 0 ∧
      J.det = -(f₂ s) ^ 2 * w ^ 4 * Δ ∧
      (f₂ s ≠ 0 → Δ = 2 * (α * ν - f s) / (w ^ 2 * f₂ s)) ∧
      (0 < Δ → f₂ s ≠ 0 →
        J.det < 0 ∧ EquilibriumUnstable (characteristic J) ∧
        ∃ lamMinus lamPlus : ℝ, lamMinus < 0 ∧ 0 < lamPlus ∧
          characteristic J = (X - C (lamMinus : ℂ)) * (X - C (lamPlus : ℂ)))) ∧
    (∀ ν : ℝ, w * deriv f (w * ν + I) = α → f₂ (w * ν + I) ≠ 0 →
      (∀ Δ : ℝ, G (state ν Δ) = 0 ↔
        Δ = 2 * (α * ν - f (w * ν + I)) / (w ^ 2 * f₂ (w * ν + I))) ∧
      ∃! Δ : ℝ, G (state ν Δ) = 0) ∧
    (∀ ν : ℝ, w * deriv f (w * ν + I) = α → f₂ (w * ν + I) = 0 →
      (α * ν = f (w * ν + I) → ∀ Δ : ℝ,
        G (state ν Δ) = 0 ∧ (characteristic (jacobian G (state ν Δ))).IsRoot 0) ∧
      (α * ν ≠ f (w * ν + I) → ∀ Δ : ℝ, G (state ν Δ) ≠ 0)) ∧
    (∀ ν Δ : ℝ, 0 ≤ ν → 0 < Δ → G (state ν Δ) = 0 →
      ¬AsymptoticallyStable G (state ν Δ) ∧
      ¬EquilibriumStable (characteristic (jacobian G (state ν Δ)))) ∧
    ((∀ s : ℝ, w * deriv f s = α → f₂ s ≠ 0) →
      ∀ (T : ℝ) (u : ℝ → MomentIndex 1 → ℝ), 0 < T → Function.Periodic u T →
        IsIntegralCurve u (fun _ => G) → (∀ t : ℝ, 0 ≤ u t μ ∧ 0 ≤ u t κ) →
        ¬∃ t₁ t₂ : ℝ, u t₁ ≠ u t₂)

end

end WantedExt.Biology.CorrelatedEquilibriaSaddleWanted
