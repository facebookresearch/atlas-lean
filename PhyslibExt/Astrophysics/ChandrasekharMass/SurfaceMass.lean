/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.HydrostaticStar
public import PhyslibExt.Astrophysics.ChandrasekharMass.Universal

/-!
# Mass and radius of every hydrostatic index-three star

Every Newtonian hydrostatic star with the ultra-relativistic electron equation of state has
the Lane–Emden radius and the Chandrasekhar mass.

## i. Overview

For a hydrostatic star (`PhyslibExt.Astrophysics.WhiteDwarf.IsHydrostaticStar`) with
`K = PhyslibExt.Astrophysics.WhiteDwarf.electronPressureCoeff ℏc m` and central density
`ρc`, the normalized density solves the index-three Volterra equation up to its first zero.
So the star is the unique regular profile, rescaled by
`a = PhyslibExt.Astrophysics.WhiteDwarf.lengthScale K G ρc`: its radius is `R = a z` and its
mass is `M = (√(3π)/2) ω (ℏc/G)^(3/2) / m²`, where `z` is the first zero and
`ω = -z² θ'(z)` the surface flux. The mass does not depend on `ρc`.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.hydrostatic_chandrasekharMass` : radius and mass of
  every hydrostatic star.

## iii. Table of contents

- A. Radius and mass of a hydrostatic star

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1 and equations (3.37), (4.21).
- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, Astrophys. J. 74 (1931) 81,
  <https://doi.org/10.1086/143324>.
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure* (1939), Chapter IV.
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-! ## A. Radius and mass of a hydrostatic star -/

/-- **Chandrasekhar mass of every hydrostatic star** (Chandrasekhar 1931). There are a
first zero `z > 0` and a surface flux `ω = -z² θ'(z) > 0` of the regular index-three
profile `θ`, a solution of the Volterra equation, such that every hydrostatic star with
the ultra-relativistic electron coefficient `K = electronPressureCoeff ℏc m` (with `ℏc` and
the mass per electron `m` positive) has radius `R = lengthScale K G ρ(0) * z` and mass
`M = (√(3π)/2) ω (ℏc/G)^(3/2) / m²`. The stellar inputs are the equilibrium equations,
the central and surface conditions, and the equation of state; the mass does not depend on
the central density. -/
theorem hydrostatic_chandrasekharMass :
    ∃ z ω : ℝ, 0 < z ∧ 0 < ω ∧
      (∃ θ : ℝ → ℝ, IsRegularProfile θ z ∧ IsSol z θ ∧
        ω = -(z ^ 2 * derivWithin θ (Icc 0 z) z)) ∧
      ∀ {H G m R : ℝ} {ρ P : ℝ → ℝ}, 0 < H → 0 < m →
        IsHydrostaticStar (electronPressureCoeff H m) G R ρ P →
        R = lengthScale (electronPressureCoeff H m) G (ρ 0) * z ∧
        mass ρ R = √(3 * π) / 2 * ω * (H / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  obtain ⟨z, ω, hz, hω, hprof, hm⟩ := chandrasekharMass
  refine ⟨z, ω, hz, hω, hprof, ?_⟩
  intro H G m R ρ P hH hme h
  let a := lengthScale (electronPressureCoeff H m) G (ρ 0)
  let b := R / a
  let η := theta ρ a (ρ 0)
  have ha : 0 < a := lengthScale_pos h.K_pos h.G_pos h.center_pos
  have hb : 0 < b := div_pos h.R_pos ha
  have hR : a * b = R := by dsimp [b]; field_simp
  have hs : IsSol b η := ⟨h.theta_continuousOn, h.volterra⟩
  have hsurf : η b = 0 := by
    dsimp only [η, theta]
    rw [hR, h.ρ_surface, zero_div, Real.zero_rpow (by norm_num)]
  have hp (x : ℝ) (hx : x ∈ Ico 0 b) : 0 < η x := by
    apply Real.rpow_pos_of_pos
    apply div_pos _ h.center_pos
    apply h.ρ_pos
    exact ⟨mul_nonneg ha.le hx.1, hR ▸ mul_lt_mul_of_pos_left hx.2 ha⟩
  obtain ⟨hbz, hmass⟩ := hm hs hb hsurf hp
  refine ⟨?_, ?_⟩
  · change R = a * z
    rw [← hbz, hR]
  · have hEq : EqOn ρ (fun s => ρ 0 * η (s / a) ^ 3) (Icc 0 R) := by
      intro r hr
      dsimp only [η, theta]
      rw [mul_div_cancel₀ r ha.ne', ← Real.rpow_mul_natCast (div_nonneg (h.nonneg r hr)
        h.center_pos.le)]
      norm_num
      field_simp [h.center_pos.ne']
    have eqm : mass ρ R = enclosedMass η a (ρ 0) b := mass_eq_enclosedMass ha.ne' h.R_pos.le hEq
    exact eqm.trans (hmass hH h.G_pos hme h.center_pos)

end PhyslibExt.Astrophysics.WhiteDwarf
