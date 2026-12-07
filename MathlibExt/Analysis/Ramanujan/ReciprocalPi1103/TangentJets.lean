/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellKPullback
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspTangent

/-! # Transfer of the Russell differential polynomial to ordinary derivatives

The derivative along a parametrized branch is `c D` for its tangent field `D`. Up to order three
this is the chain rule with derivatives of the change of variable `c, c', c''`. The weight-six
covariance of `RussellK` transports an exact tangent-field identity to the ordinary ones. -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Filter Set Legendre14
open scoped Topology
noncomputable section

private theorem third_jet {f f₁ f₂ f₃ c : ℝ → ℝ} {x : ℝ} (hc : AnalyticAt ℝ c x)
    (h0 : ∀ᶠ t in 𝓝 x, HasDerivAt f (c t * f₁ t) t)
    (h1 : ∀ᶠ t in 𝓝 x, HasDerivAt f₁ (c t * f₂ t) t)
    (h2 : ∀ᶠ t in 𝓝 x, HasDerivAt f₂ (c t * f₃ t) t) :
    deriv f x = c x*f₁ x ∧
    deriv (deriv f) x = deriv c x*f₁ x + c x^2*f₂ x ∧
    deriv (deriv (deriv f)) x = deriv (deriv c) x*f₁ x + 3*c x*deriv c x*f₂ x + c x^3*f₃ x := by
  have d0 : deriv f =ᶠ[𝓝 x] (fun t => c t * f₁ t) := h0.mono (fun _ ht => ht.deriv)
  have d1 : deriv (deriv f) =ᶠ[𝓝 x] (fun t => deriv c t*f₁ t + c t^2*f₂ t) := by
    filter_upwards [eventually_eventually_nhds.mpr d0,hc.eventually_analyticAt,h1] with t ht hct hf
    have h := (hct.differentiableAt.hasDerivAt.mul hf).congr_of_eventuallyEq ht
    rw [h.deriv]; ring
  have H := (hc.deriv.differentiableAt.hasDerivAt.mul h1.self_of_nhds).add
    ((hc.differentiableAt.hasDerivAt.pow 2).mul h2.self_of_nhds)
  have H' := (H.congr_of_eventuallyEq d1).deriv
  exact ⟨d0.eq_of_nhds, d1.eq_of_nhds, H'.trans (by simp only [Pi.pow_apply]; ring)⟩

/- At a regular point, the vanishing of the 249-term polynomial in tangent-field coordinates
implies its vanishing on the ordinary derivatives of the same functions. -/
theorem K_of_tangent_jets {S U S₁ S₂ S₃ U₁ U₂ U₃ c : ℝ → ℝ} {x : ℝ} (hc : AnalyticAt ℝ c x)
    (hS : ∀ᶠ t in 𝓝 x, HasDerivAt S (c t * S₁ t) t)
    (hS₁ : ∀ᶠ t in 𝓝 x, HasDerivAt S₁ (c t * S₂ t) t)
    (hS₂ : ∀ᶠ t in 𝓝 x, HasDerivAt S₂ (c t * S₃ t) t)
    (hU : ∀ᶠ t in 𝓝 x, HasDerivAt U (c t * U₁ t) t)
    (hU₁ : ∀ᶠ t in 𝓝 x, HasDerivAt U₁ (c t * U₂ t) t)
    (hU₂ : ∀ᶠ t in 𝓝 x, HasDerivAt U₂ (c t * U₃ t) t)
    (hK : RussellK (S x) (U x) (S₁ x) (S₂ x) (S₃ x) (U₁ x) (U₂ x) (U₃ x) = 0) :
    RussellK (S x) (U x) (deriv S x) (deriv (deriv S) x) (deriv (deriv (deriv S)) x)
      (deriv U x) (deriv (deriv U) x) (deriv (deriv (deriv U)) x) = 0 := by
  obtain ⟨s₁,s₂,s₃⟩ := third_jet hc hS hS₁ hS₂
  obtain ⟨u₁,u₂,u₃⟩ := third_jet hc hU hU₁ hU₂
  rw [s₁,s₂,s₃,u₁,u₂,u₃, RussellK_reparam, hK, mul_zero]

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
