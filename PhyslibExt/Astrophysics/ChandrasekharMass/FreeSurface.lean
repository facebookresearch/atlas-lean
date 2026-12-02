/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.SurfaceMass

/-!
# Zero surface pressure and continuous boundary values
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- With the ultra-relativistic equation of state, pressure tending to zero forces
the density to tend to zero from inside. No differentiability at the surface is assumed. -/
theorem density_tendsto_zero_of_pressure {ρ P : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hpos : ∀ r ∈ Ico 0 R, 0 < ρ r)
    (heos : ∀ r ∈ Ico 0 R, P r = K * ρ r ^ (4 / 3 : ℝ))
    (hlim : Tendsto P (𝓝[<] R) (𝓝 0)) : Tendsto ρ (𝓝[<] R) (𝓝 0) := by
  have ht := (hlim.div_const K).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 4))
  simp only [zero_div, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hR] with r hr
  rw [heos r hr, mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul (hpos r hr).le]
  norm_num

/-- Changing a density only at its surface cannot change any enclosed mass.
A singleton has measure zero, including at the upper endpoint. -/
theorem mass_update_surface (ρ : ℝ → ℝ) (R r : ℝ) :
    mass (Function.update ρ R 0) r = mass ρ r := by
  unfold mass
  apply intervalIntegral.integral_congr_ae_restrict
  have hz := ae_restrict_of_ae (s := uIoc (0 : ℝ) r) (Measure.ae_ne volume R)
  filter_upwards [hz] with x hx
  simp only [Function.update_of_ne hx]

end PhyslibExt.Astrophysics.WhiteDwarf

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Data at the stellar surface are limits, not values of arbitrary extensions past `R`.
The Newtonian mass formula therefore applies without prescribing values at `R`. -/
structure FreeSurfaceModel (K G R : ℝ) (ρ P : ℝ → ℝ) : Prop where
  K_pos : 0 < K
  G_pos : 0 < G
  R_pos : 0 < R
  density_continuous : ContinuousOn ρ (Ico 0 R)
  density_pos : ∀ r ∈ Ico 0 R, 0 < ρ r
  pressure_smooth : ContDiffOn ℝ 1 P (Ico 0 R)
  pressure_zero : Tendsto P (𝓝[<] R) (𝓝 0)
  eos : ∀ r ∈ Ico 0 R, P r = K * ρ r ^ (4 / 3 : ℝ)
  hydro : ∀ r ∈ Ioo 0 R, deriv P r = -G * mass ρ r * ρ r / r ^ 2

/-- Fill in both endpoint values by zero. The pressure limit, not an assumed density
limit, gives the continuous density extension. -/
theorem FreeSurfaceModel.close {K G R : ℝ} {ρ P : ℝ → ℝ} (h : FreeSurfaceModel K G R ρ P) :
    IsHydrostaticStar K G R (Function.update ρ R 0) (Function.update P R 0) := by
  let ρ₁ := Function.update ρ R 0
  let P₁ := Function.update P R 0
  have eρ : EqOn ρ₁ ρ (Ico 0 R) := fun _ hx => Function.update_of_ne hx.2.ne _ _
  have eP : EqOn P₁ P (Ico 0 R) := fun _ hx => Function.update_of_ne hx.2.ne _ _
  have hd : DifferentiableOn ℝ P (Ioo 0 R) :=
    (h.pressure_smooth.differentiableOn one_ne_zero).mono (fun _ hx => ⟨hx.1.le, hx.2⟩)
  have hρlim := density_tendsto_zero_of_pressure h.R_pos h.K_pos h.density_pos h.eos h.pressure_zero
  refine ⟨h.K_pos, h.G_pos, h.R_pos, continuousOn_update_surface h.R_pos.le h.density_continuous
    hρlim, fun r hr => ?_, Function.update_self .., ?_, ?_, ?_⟩
  · rw [show Function.update ρ R 0 r = ρ r from eρ hr]
    exact h.density_pos r hr
  · intro r hr
    rcases eq_or_lt_of_le hr.2 with hr' | hlt
    · subst r
      simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    · have hx : r ∈ Ico 0 R := ⟨hr.1, hlt⟩
      change P₁ r = K * ρ₁ r ^ (4 / 3 : ℝ)
      rw [eP hx, eρ hx, h.eos r hx]
  · exact hd.congr (fun _ hx => eP ⟨hx.1.le, hx.2⟩)
  · intro r hr
    have hlocal : P₁ =ᶠ[𝓝 r] P := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy using eP ⟨hy.1.le, hy.2⟩
    change deriv P₁ r = -G * mass (Function.update ρ R 0) r * ρ₁ r / r ^ 2
    rw [hlocal.deriv_eq, mass_update_surface, eρ ⟨hr.1.le, hr.2⟩, h.hydro r hr]

end PhyslibExt.Astrophysics.WhiteDwarf
