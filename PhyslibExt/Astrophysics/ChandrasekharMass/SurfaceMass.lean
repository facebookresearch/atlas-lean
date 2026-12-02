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
# Mass and radius of every physical index-three equilibrium
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology
open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Every physical hydrostatic sphere has the same Lane–Emden surface and the same
mass at fixed composition. The only stellar inputs are the equilibrium equations,
central and surface conditions, and the ultra-relativistic equation of state. -/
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
  · have eqm : mass ρ R = enclosedMass η a (ρ 0) b := by
      unfold mass enclosedMass
      rw [hR]
      apply intervalIntegral.integral_congr
      intro r hr
      dsimp only [η, theta]
      have hr' : r ∈ Icc 0 R := by simpa only [uIcc_of_le h.R_pos.le] using hr
      rw [mul_div_cancel₀ r ha.ne', ← Real.rpow_mul_natCast (div_nonneg (h.nonneg r hr')
        h.center_pos.le)]
      norm_num [h.center_pos.ne']
      left
      field_simp [h.center_pos.ne']
    exact eqm.trans (hmass hH h.G_pos hme h.center_pos)

end PhyslibExt.Astrophysics.WhiteDwarf
