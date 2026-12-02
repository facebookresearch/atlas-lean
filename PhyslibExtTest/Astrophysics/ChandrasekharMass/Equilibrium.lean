/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.Limit

/-!
# Tests of the physical and dimensionless descriptions
-/

public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf.Test

/-- Round trip: the normalized density of the rescaled star is the profile itself. -/
theorem theta_of_profileStar {θ : ℝ → ℝ} {z K G ρc : ℝ} (h : IsRegularProfile θ z)
    (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    ∀ x ∈ Icc 0 z, theta (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3)
      (lengthScale K G ρc) ρc x = θ x := by
  have hapos : 0 < lengthScale K G ρc := by unfold lengthScale; positivity
  intro x hx
  have h0 : 0 ≤ θ x := by
    rcases eq_or_lt_of_le hx.2 with e | lt
    · rw [e, h.surface]
    · exact (h.positive x ⟨hx.1, lt⟩).le
  change ((ρc * θ (lengthScale K G ρc * x / lengthScale K G ρc) ^ 3) / ρc) ^ ((1 : ℝ) / 3) = θ x
  rw [mul_div_cancel_left₀ x hapos.ne', mul_div_cancel_left₀ _ hρ.ne',
    ← rpow_natCast, ← rpow_mul h0]
  norm_num

/-- Converse applied to the forward witness reproduces the Volterra equation for `θ`
on `[0, z]` (consistency of the two directions and of the two length scales). -/
theorem volterra_of_profile {θ : ℝ → ℝ} {z K G ρc : ℝ} (h : IsRegularProfile θ z)
    (hK : 0 < K) (hG : 0 < G) (hρ : 0 < ρc) :
    ∀ x ∈ Icc 0 z, θ x = 1 - ∫ s in (0 : ℝ)..x, s * (1 - s / x) * θ s ^ 3 := by
  obtain ⟨hs, hc⟩ := isHydrostaticStar_of_regularProfile h hK hG hρ
  have hapos : 0 < lengthScale K G ρc := by unfold lengthScale; positivity
  have hV := hs.volterra
  have hc2 : ρc * θ (0 / lengthScale K G ρc) ^ 3 = ρc := hc
  beta_reduce at hV
  rw [hc2, mul_div_cancel_left₀ z hapos.ne'] at hV
  intro x hx
  have e := hV x hx
  rw [theta_of_profileStar h hK hG hρ x hx] at e
  rw [e]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs'
  rw [uIcc_of_le hx.1] at hs'
  simp only
  rw [theta_of_profileStar h hK hG hρ s ⟨hs'.1, hs'.2.trans hx.2⟩]

/-- Classification: every hydrostatic star of central density `ρc` is the rescaled
regular profile, with radius `a z`. -/
theorem classify {θ : ℝ → ℝ} {z K G R ρc : ℝ} {ρ P : ℝ → ℝ} (h : IsRegularProfile θ z)
    (hρ : 0 < ρc) (hstar : IsHydrostaticStar K G R ρ P) (hc : ρ 0 = ρc) :
    R = lengthScale K G ρc * z ∧
      EqOn ρ (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3) (Icc 0 R) := by
  obtain ⟨hs, hc'⟩ := isHydrostaticStar_of_regularProfile h hstar.K_pos hstar.G_pos hρ
  obtain ⟨hR, hEq, _⟩ := hstar.unique hs (hc.trans hc'.symm)
  exact ⟨hR, hEq⟩

end PhyslibExt.Astrophysics.WhiteDwarf.Test
