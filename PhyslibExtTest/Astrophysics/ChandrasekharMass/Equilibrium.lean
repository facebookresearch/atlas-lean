/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.Limit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests of the physical and dimensionless descriptions

* Round trips between the physical star and the dimensionless profile.
* Closed-form values of the Volterra operator and the candidate derivatives for the
  constant profile `θ = 1`, which is not a solution.
* The free-surface model ignores whatever values are assigned at the surface.
* Classification of free-surface stars through the closed hydrostatic star.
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
  have hapos : 0 < lengthScale K G ρc := lengthScale_pos hK hG hρ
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
  have hapos : 0 < lengthScale K G ρc := lengthScale_pos hK hG hρ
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

/-! ### The constant profile `θ = 1`

For `θ = 1` the operator and the candidate derivatives have closed forms. The values are
computed here from the integrals themselves, so a sign, factor or endpoint change in the
definitions of `T`, `D1` or `D2` breaks these tests. -/

/-- The Volterra kernel vanishes at both ends of the integration interval. -/
theorem kernel_endpoints {x : ℝ} (hx : x ≠ 0) : K x 0 = 0 ∧ K x x = 0 := by
  simp [K, div_self hx]

/-- At the centre the operator returns `1` for every profile. -/
theorem T_center (θ : ℝ → ℝ) : T θ 0 = 1 := by
  simp [T]

/-- For `θ = 1` and `x > 0`, `Tθ(x) = 1 - x² / 6`. -/
theorem T_const_one {x : ℝ} (hx : 0 < x) : T (fun _ => 1) x = 1 - x ^ 2 / 6 := by
  have e : (fun s : ℝ => K x s * (fun _ : ℝ => (1 : ℝ)) s ^ 3) = fun s => s - x⁻¹ * s ^ 2 := by
    funext s
    simp only [K, one_pow, mul_one]
    field_simp
  unfold T
  rw [e, intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const_mul,
    integral_pow]
  · field_simp
    ring
  · exact intervalIntegral.intervalIntegrable_id
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _

/-- For `θ = 1` and `x > 0`, the candidate first derivative is `-x / 3`. -/
theorem D1_const_one {x : ℝ} (hx : 0 < x) : D1 (fun _ => 1) x = -x / 3 := by
  unfold D1 Bint
  simp only [one_pow, mul_one, integral_pow]
  field_simp
  ring

/-- For `θ = 1` and `x > 0`, the candidate second derivative is `-1 / 3`. -/
theorem D2_const_one {x : ℝ} (hx : 0 < x) : D2 (fun _ => 1) x = -1 / 3 := by
  unfold D2 Bint
  simp only [one_pow, mul_one, integral_pow]
  field_simp
  ring

/-- At `θ = 1`, the *candidate* derivatives satisfy `D2 + (2/x) D1 + 1 = 0`.
They are not the derivatives of the constant function, which is not a solution. -/
theorem const_one_ode_residual {x : ℝ} (hx : 0 < x) :
    D2 (fun _ => 1) x + 2 / x * D1 (fun _ => 1) x + (1 : ℝ) ^ 3 = 0 := by
  rw [D2_const_one hx, D1_const_one hx]
  field_simp
  ring

/-- The constant profile is not a regular-centre solution on any `[0, b]` with `b > 0`. -/
theorem const_one_not_sol {b : ℝ} (hb : 0 < b) : ¬ IsSol b (fun _ => 1) := by
  intro h
  have e := h.2 b ⟨hb.le, le_rfl⟩
  rw [T_const_one hb] at e
  have := pow_pos hb 2
  linarith

/-! ### Free-surface model: values at the surface are not data -/

/-- Assigning any value to the density at `R` changes no enclosed mass. -/
theorem mass_update_endpoint (ρ : ℝ → ℝ) (R a r : ℝ) :
    mass (Function.update ρ R a) r = mass ρ r := by
  unfold mass
  apply intervalIntegral.integral_congr_ae_restrict
  have hz := ae_restrict_of_ae (s := uIoc (0 : ℝ) r) (Measure.ae_ne volume R)
  filter_upwards [hz] with x hx
  simp only [Function.update_of_ne hx]

/-- Assigning arbitrary values to density and pressure at `R` keeps a free-surface model a
free-surface model. -/
theorem freeSurfaceModel_update {K G R : ℝ} {ρ P : ℝ → ℝ} (h : FreeSurfaceModel K G R ρ P)
    (a b : ℝ) : FreeSurfaceModel K G R (Function.update ρ R a) (Function.update P R b) where
  K_pos := h.K_pos
  G_pos := h.G_pos
  R_pos := h.R_pos
  density_continuous :=
    h.density_continuous.congr fun x hx => Function.update_of_ne hx.2.ne _ _
  density_pos := fun r hr => by
    rw [Function.update_of_ne hr.2.ne]
    exact h.density_pos r hr
  pressure_smooth := h.pressure_smooth.congr fun x hx => Function.update_of_ne hx.2.ne _ _
  pressure_zero := h.pressure_zero.congr'
    (eventually_nhdsWithin_of_forall fun x hx => (Function.update_of_ne (ne_of_lt hx) _ _).symm)
  eos := fun r hr => by
    rw [Function.update_of_ne hr.2.ne, Function.update_of_ne hr.2.ne]
    exact h.eos r hr
  hydro := fun r hr => by
    have hl : Function.update P R b =ᶠ[𝓝 r] P := by
      filter_upwards [Iio_mem_nhds hr.2] with y hy using Function.update_of_ne (ne_of_lt hy) _ _
    rw [hl.deriv_eq, mass_update_endpoint, Function.update_of_ne hr.2.ne]
    exact h.hydro r hr

/-- A genuine free-surface star (from the existence theorem) with two different, deliberately
unphysical surface assignments: density `1` or `-2` and pressure `5` or `7` at `R`. Both are
free-surface models, they agree on the interior, enclose the same mass at every radius
(including `R`), and close to the same hydrostatic star. -/
example : ∃ (R : ℝ) (ρ₁ ρ₂ P₁ P₂ : ℝ → ℝ),
    FreeSurfaceModel 1 1 R ρ₁ P₁ ∧ FreeSurfaceModel 1 1 R ρ₂ P₂ ∧
      ρ₁ R = 1 ∧ ρ₂ R = -2 ∧ P₁ R = 5 ∧ P₂ R = 7 ∧ ρ₁ 0 = 1 ∧ ρ₂ 0 = 1 ∧
      EqOn ρ₁ ρ₂ (Ico 0 R) ∧ EqOn P₁ P₂ (Ico 0 R) ∧ (∀ r, mass ρ₁ r = mass ρ₂ r) ∧
      Function.update ρ₁ R 0 = Function.update ρ₂ R 0 ∧
      Function.update P₁ R 0 = Function.update P₂ R 0 := by
  obtain ⟨R, ρ, P, h, h0⟩ := exists_freeSurface (K := 1) (G := 1) (ρc := 1) one_pos one_pos one_pos
  have hne : (0 : ℝ) ≠ R := h.R_pos.ne
  refine ⟨R, Function.update ρ R 1, Function.update ρ R (-2), Function.update P R 5,
    Function.update P R 7, freeSurfaceModel_update h 1 5, freeSurfaceModel_update h (-2) 7,
    by simp, by simp, by simp, by simp, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun r => ?_,
    by simp, by simp⟩
  · rw [Function.update_of_ne hne, h0]
  · rw [Function.update_of_ne hne, h0]
  · simp only [Function.update_of_ne hx.2.ne]
  · simp only [Function.update_of_ne hx.2.ne]
  · rw [mass_update_endpoint, mass_update_endpoint]

/-! ### Classification through the closed star -/

/-- Integration with `PhyslibExt.Astrophysics.WhiteDwarf.classify`: a free-surface star of
central density `ρc` has radius `a z`, interior density equal to the rescaled profile, and
surface mass equal to the profile's enclosed mass with length scale `a`. -/
theorem freeSurface_classified {θ : ℝ → ℝ} {z K G R ρc : ℝ} {ρ P : ℝ → ℝ}
    (hθ : IsRegularProfile θ z) (hρ : 0 < ρc) (h : FreeSurfaceModel K G R ρ P)
    (h0 : ρ 0 = ρc) :
    R = lengthScale K G ρc * z ∧
      EqOn ρ (fun r => ρc * θ (r / lengthScale K G ρc) ^ 3) (Ico 0 R) ∧
      mass ρ R = enclosedMass θ (lengthScale K G ρc) ρc z := by
  have h0' : Function.update ρ R 0 0 = ρc := (Function.update_of_ne h.R_pos.ne _ _).trans h0
  obtain ⟨hR, hEq⟩ := PhyslibExt.Astrophysics.WhiteDwarf.classify hθ hρ h.close h0'
  refine ⟨hR, fun x hx => ?_, ?_⟩
  · have e := hEq (Ico_subset_Icc_self hx)
    rwa [Function.update_of_ne hx.2.ne] at e
  · rw [← mass_update_endpoint ρ R 0 R]
    have ha := lengthScale_pos h.K_pos h.G_pos hρ
    have hb : R / lengthScale K G ρc = z := (div_eq_iff ha.ne').2 (by rw [hR, mul_comm])
    simpa only [hb] using mass_eq_enclosedMass ha.ne' h.R_pos.le hEq

end PhyslibExt.Astrophysics.WhiteDwarf.Test
