/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Rescaling a positive Michaelis–Menten reduced trajectory

A supplied positive trajectory with the Michaelis–Menten derivative and positive initial
concentration is rescaled in state and time to solve the normalized reduced equation on every
real window. The proof uses the chain rule and algebraic normalization, and identifies the
clock for every positive enzyme concentration.

Source: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis–Menten reaction mechanism at low enzyme
concentrations", Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1,
Equations (2)–(4) and footnote 1, for the reduced equation `ds/dt = -k₂ e₀ s / (K_M + s)`
and the initial value `s(0) = s₀`. The source does not prove the rescaled statement; the
forward change of variables uses `HasDerivAt.comp`.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ReducedTrajectoryRescaling

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- Let `k₁ > 0`, `kb ≥ 0`, `k₂ > 0` and `s₀ > 0`, and write `K_M = (kb + k₂) / k₁`
(`michaelisConstant`), `κ = K_M / s₀` (`qssaKappa`) and `σ = s₀ + K_M`. Let `Sbar : ℝ → ℝ`
satisfy `Sbar 0 = s₀` and, at every `τ ≥ 0`, `0 < Sbar τ` and the two-sided derivative
`-k₂ * Sbar τ / (K_M + Sbar τ)`. Then `w θ = Sbar (σ * θ / k₂) / s₀` satisfies `w 0 = 1`
and, at every `θ ≥ 0`, `0 < w θ` and the two-sided derivative `-(1 + κ) * w θ / (κ + w θ)`,
which equals `reducedField` at `w θ`. It also satisfies `IsReducedSolutionOn` on `[0, T]`
for every real `T`. For every `e₀ > 0` and every real `θ`, with `t_S` the `slowTimeScale`,
`e₀ * t_S * θ = σ * θ / k₂` and `w θ = Sbar (e₀ * t_S * θ) / s₀`.

Source: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis–Menten reaction mechanism at low enzyme
concentrations", Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1,
Equations (2)–(4) and footnote 1, for the reduced equation `ds/dt = -k₂ e₀ s / (K_M + s)`
and the initial value `s(0) = s₀`. The source does not prove the rescaled statement; the
forward change of variables uses `HasDerivAt.comp`. -/
public theorem rescaled_positive_trajectory_solves_reduced
    (k₁ kb k₂ s₀ : ℝ) (Sbar : ℝ → ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (hs₀ : 0 < s₀)
    (hS_initial : Sbar 0 = s₀)
    (hS_pos : ∀ τ : ℝ, 0 ≤ τ → 0 < Sbar τ)
    (hS_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt Sbar (-k₂ * Sbar τ / (michaelisConstant k₁ kb k₂ + Sbar τ)) τ) :
    let κ := qssaKappa k₁ kb k₂ s₀
    let σ := s₀ + michaelisConstant k₁ kb k₂
    let w : ℝ → ℝ := fun θ ↦ Sbar (σ * θ / k₂) / s₀
    w 0 = 1 ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < w θ) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        HasDerivAt w (-(1 + κ) * w θ / (κ + w θ)) θ ∧
          -(1 + κ) * w θ / (κ + w θ) = reducedField k₁ kb k₂ s₀ (w θ)) ∧
      (∀ T : ℝ, IsReducedSolutionOn k₁ kb k₂ s₀ T w) ∧
      (∀ e₀ : ℝ, 0 < e₀ → ∀ θ : ℝ,
        e₀ * slowTimeScale k₁ kb k₂ s₀ e₀ * θ = σ * θ / k₂ ∧
          w θ = Sbar (e₀ * slowTimeScale k₁ kb k₂ s₀ e₀ * θ) / s₀)
    := by
  let κ := qssaKappa k₁ kb k₂ s₀
  let σ := s₀ + michaelisConstant k₁ kb k₂
  let w : ℝ → ℝ := fun θ ↦ Sbar (σ * θ / k₂) / s₀
  have hK := michaelisConstant_pos hk₁ hkb hk₂
  have hσ : 0 < σ := add_pos hs₀ hK
  have hclock (θ : ℝ) (hθ : 0 ≤ θ) : 0 ≤ σ * θ / k₂ :=
    div_nonneg (mul_nonneg hσ.le hθ) hk₂.le
  have hw_initial : w 0 = 1 := by
    simp [w, hS_initial, hs₀.ne']
  have hw_pos (θ : ℝ) (hθ : 0 ≤ θ) : 0 < w θ :=
    div_pos (hS_pos _ (hclock θ hθ)) hs₀
  have hw_deriv (θ : ℝ) (hθ : 0 ≤ θ) :
      HasDerivAt w (-(1 + κ) * w θ / (κ + w θ)) θ := by
    have hc : HasDerivAt (fun θ : ℝ ↦ σ * θ / k₂) (σ / k₂) θ := by
      simpa using ((hasDerivAt_id' θ).const_mul σ).div_const k₂
    have hd := ((hS_deriv _ (hclock θ hθ)).comp θ hc).div_const s₀
    have hden : michaelisConstant k₁ kb k₂ + Sbar (σ * θ / k₂) ≠ 0 :=
      (add_pos hK (hS_pos _ (hclock θ hθ))).ne'
    have hscaled : κ + w θ ≠ 0 :=
      (add_pos (qssaKappa_pos hk₁ hkb hk₂ hs₀) (hw_pos θ hθ)).ne'
    apply hd.congr_deriv
    dsimp only [κ, σ, w, qssaKappa] at hscaled ⊢
    field_simp [hs₀.ne', hk₂.ne', hden, hscaled]
  have hfield (θ : ℝ) :
      -(1 + κ) * w θ / (κ + w θ) = reducedField k₁ kb k₂ s₀ (w θ) := by
    simp only [reducedField, mmRate, κ, neg_div, neg_mul]
  refine ⟨hw_initial, hw_pos, fun θ hθ ↦ ⟨hw_deriv θ hθ, hfield θ⟩, ?_, ?_⟩
  · intro T
    refine ⟨hw_initial, fun θ hθ ↦ ?_⟩
    rw [← hfield θ]
    exact hw_deriv θ hθ.1
  · intro e₀ he₀ θ
    have hc : e₀ * slowTimeScale k₁ kb k₂ s₀ e₀ * θ = σ * θ / k₂ := by
      dsimp only [slowTimeScale, σ]
      field_simp [hk₂.ne', he₀.ne']
    exact ⟨hc, by change Sbar (σ * θ / k₂) / s₀ = _; rw [hc]⟩

end Domains.Biology.Dynamics.ReducedTrajectoryRescaling
