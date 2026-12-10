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

A free surface is specified by the limit of the pressure from inside the star.

## i. Overview

The equations do not constrain the values assigned to density and pressure at or outside
`R`. A positive polytropic coefficient and the equation of state give `ρ(r) → 0` as `r → R⁻`.
Setting `ρ(R)` and `P(R)` to zero thus gives the boundary conditions for the closed-interval
model, without changing the density integral.

## ii. Key results

- `FreeSurfaceModel` specifies the physical interior and the one-sided surface condition.
- `FreeSurfaceModel.close` supplies the two surface values in `IsHydrostaticStar`.

## iii. Table of contents

- A. Density limit and invariance of enclosed mass
- B. From a free surface to a closed-interval star

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1: surface and mass of a polytrope.

## A. Density limit and invariance of enclosed mass
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Let `K > 0` and `R > 0`, and let the density `ρ` be positive on `[0, R)` with the
ultra-relativistic equation of state `P = K ρ^(4/3)` there. If the pressure tends to zero as
`r → R` from inside, so does the density. No differentiability at the surface is assumed. -/
lemma density_tendsto_zero_of_pressure {ρ P : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hpos : ∀ r ∈ Ico 0 R, 0 < ρ r)
    (heos : ∀ r ∈ Ico 0 R, P r = K * ρ r ^ (4 / 3 : ℝ))
    (hlim : Tendsto P (𝓝[<] R) (𝓝 0)) : Tendsto ρ (𝓝[<] R) (𝓝 0) := by
  have ht := (hlim.div_const K).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 4))
  simp only [zero_div, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hR] with r hr
  rw [heos r hr, mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul (hpos r hr).le]
  norm_num

/-- Setting a density to `0` at its surface `R` does not change any enclosed mass.
A singleton has measure zero, including at the upper endpoint. -/
lemma mass_update_surface (ρ : ℝ → ℝ) (R r : ℝ) :
    mass (Function.update ρ R 0) r = mass ρ r := by
  unfold mass
  apply intervalIntegral.integral_congr_ae_restrict
  have hz := ae_restrict_of_ae (s := uIoc (0 : ℝ) r) (Measure.ae_ne volume R)
  filter_upwards [hz] with x hx
  simp only [Function.update_of_ne hx]

/-! ## B. From a free surface to a closed-interval star -/

/-- A spherical Newtonian star with `K, G, R > 0`. Density is continuous and positive on
`[0,R)`; pressure is C¹ there, obeys `P = Kρ^(4/3)` and tends to zero as `r → R⁻`.
On `0 < r < R` hydrostatic balance is `P′(r) = -G m(r) ρ(r) / r²`, with enclosed mass
`m(r) = ∫₀ʳ 4πs²ρ(s) ds`. Neither function is constrained at or beyond `R`. -/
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

/-- Setting `ρ(R) = P(R) = 0`, and leaving the central and interior values unchanged, turns a
free-surface model into an `IsHydrostaticStar K G R`. The pressure limit and equation of state
imply the density limit needed for a continuous extension. -/
lemma FreeSurfaceModel.close {K G R : ℝ} {ρ P : ℝ → ℝ} (h : FreeSurfaceModel K G R ρ P) :
    IsHydrostaticStar K G R (Function.update ρ R 0) (Function.update P R 0) := by
  let ρ₁ := Function.update ρ R 0
  let P₁ := Function.update P R 0
  have eρ : EqOn ρ₁ ρ (Ico 0 R) := fun _ hx => Function.update_of_ne hx.2.ne _ _
  have eP : EqOn P₁ P (Ico 0 R) := fun _ hx => Function.update_of_ne hx.2.ne _ _
  have hd : DifferentiableOn ℝ P (Ioo 0 R) :=
    (h.pressure_smooth.differentiableOn one_ne_zero).mono (fun _ hx => ⟨hx.1.le, hx.2⟩)
  have hρlim := density_tendsto_zero_of_pressure h.R_pos h.K_pos h.density_pos h.eos h.pressure_zero
  have hρcont : ContinuousOn ρ₁ (Icc 0 R) := by
    rw [show ρ₁ = Function.update ρ R 0 from rfl, continuousOn_update_iff, Icc_sdiff_right]
    exact ⟨h.density_continuous, fun _ => hρlim.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)⟩
  refine ⟨h.K_pos, h.G_pos, h.R_pos, hρcont, fun r hr => ?_,
    Function.update_self .., ?_, ?_, ?_⟩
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
