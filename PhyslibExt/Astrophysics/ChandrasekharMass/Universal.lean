/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.Profile

/-!
# The Chandrasekhar mass

Every star of the cold, ultra-relativistic index-three model has the same mass,
independent of its central density.

## i. Overview

The regular index-three Lane–Emden profile has a unique first zero `z` and a surface flux
`ω = -z² θ'(z) > 0`. Every stellar profile in this model is the same function of the
dimensionless radius, so its mass is the dimensional prefactor of
`PhyslibExt.Astrophysics.WhiteDwarf.chandrasekharMass_of_regularProfile` times `ω`:

  `M = (√(3π) / 2) · ω · (ℏc / G)^(3/2) / m²`,

where `m = μₑ mᵤ` is the mass per electron. The central density does not appear.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.chandrasekharMass` : the mass formula, with no
  solution, existence, uniqueness or numerical value of `z` or `ω` as a hypothesis.

## iii. Table of contents

- A. The mass of every index-three star

## iv. References

- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, University of
  Chicago Press (1939), Chapter IV: the mass of a polytrope from the Lane–Emden function.
- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University
  (2011), §4.1: the index-three polytrope and the Chandrasekhar mass.

The mass formula is taken from these sources; the Lean proof is written for this library.
-/

@[expose] public section

open Set Real LaneEmden3 PhyslibExt.Astrophysics.WhiteDwarf

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-!

## A. The mass of every index-three star

-/

/-- **Chandrasekhar mass of the ideal index-three white dwarf.** There are a surface
radius `z > 0` and a flux `ω > 0` of the regular profile, `ω = -z² θ'(z)`, such that every
solution `η` on `[0, b]` that is positive on `[0, b)` and vanishes at `b > 0` has `b = z`,
and for all `hc, G, m, ρc > 0` (`hc` stands for `ℏc`) its mass up to the surface is
`√(3π)/2 · ω · (hc/G)^(3/2) / m²`. Here `m = μₑ mᵤ` is the mass per electron, and the
length scale is `lengthScale (electronPressureCoeff ℏc m) G ρc`. -/
theorem chandrasekharMass :
    ∃ z ω : ℝ, 0 < z ∧ 0 < ω ∧
      (∃ θ : ℝ → ℝ, IsRegularProfile θ z ∧ IsSol z θ ∧
        ω = -(z ^ 2 * derivWithin θ (Icc 0 z) z)) ∧
      ∀ {η : ℝ → ℝ} {b : ℝ}, IsSol b η → 0 < b → η b = 0 →
        (∀ x ∈ Ico 0 b, 0 < η x) → b = z ∧
        ∀ {hc G m ρc : ℝ}, 0 < hc → 0 < G → 0 < m → 0 < ρc →
          enclosedMass η (lengthScale (electronPressureCoeff hc m) G ρc) ρc b =
            √(3 * π) / 2 * ω * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  obtain ⟨θ, z, hθ, hs, huniq⟩ := exists_unique_indexThree_profile
  let ω := -(z ^ 2 * derivWithin θ (Icc 0 z) z)
  have hpos : 0 < ω := by
    rw [show ω = _ from (hθ.massIntegral ⟨hθ.radius_pos.le, le_rfl⟩).symm]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hθ.radius_pos
    · apply ContinuousOn.intervalIntegrable_of_Icc hθ.radius_pos.le
      exact (continuous_id.continuousOn.pow 2).mul (hs.1.pow 3)
    · intro x hx
      exact mul_pos (sq_pos_of_pos hx.1) (pow_pos (hθ.positive _ ⟨hx.1.le, hx.2⟩) 3)
  refine ⟨z, ω, hθ.radius_pos, hpos, ⟨θ, hθ, hs, rfl⟩, ?_⟩
  intro η b hη hb hz hp
  obtain ⟨hbz, he⟩ := huniq hη hb hz hp
  subst b
  refine ⟨rfl, ?_⟩
  intro hc G m ρc hhc hG hm hρ
  let a := lengthScale (electronPressureCoeff hc m) G ρc
  have hK : 0 < electronPressureCoeff hc m := electronPressureCoeff_pos hhc hm
  have ha : 0 < a := lengthScale_pos hK hG hρ
  have hei : (∫ x in (0 : ℝ)..z, x ^ 2 * η x ^ 3) = ∫ x in (0 : ℝ)..z, x ^ 2 * θ x ^ 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change x ^ 2 * η x ^ 3 = x ^ 2 * θ x ^ 3
    rw [he (show x ∈ Icc 0 z by simpa only [uIcc_of_le hθ.radius_pos.le] using hx)]
  calc enclosedMass η a ρc z = enclosedMass θ a ρc z := by
         rw [enclosedMass_eq_dimensionless η ha, enclosedMass_eq_dimensionless θ ha, hei]
       _ = _ := chandrasekharMass_of_regularProfile hθ hhc hG hm hρ

end PhyslibExt.Astrophysics.WhiteDwarf

end
