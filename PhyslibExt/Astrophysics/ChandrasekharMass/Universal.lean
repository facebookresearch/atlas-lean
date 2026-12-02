/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Astrophysics.ChandrasekharMass.Profile
import PhyslibExt.Astrophysics.LaneEmden.Index3.Continuation

/-!
# The Chandrasekhar mass of the ideal index-three white dwarf

The regular, normalized index-three Lane–Emden profile exists, has a finite first zero
and is unique through it. Its surface flux is a positive coefficient `ω`, so every star
of this model has the same mass
`√(3π)/2 · ω · (ℏc/G)^(3/2) / m²`, independent of the central density.

## Main results

* `LaneEmden3.universalMass_of_continuation`: the statement under the continuation
  property `LaneEmden3.ForwardContinuation`.
* `PhyslibExt.Astrophysics.WhiteDwarf.exists_smooth_indexThree_profile`,
  `PhyslibExt.Astrophysics.WhiteDwarf.exists_unique_indexThree_profile`: existence and
  uniqueness of the profile.
* `PhyslibExt.Astrophysics.WhiteDwarf.chandrasekharMass`: the mass formula with no
  solution, existence, uniqueness or numerical value as a hypothesis.

The model is the cold, ultra-relativistic electron gas; see
O. R. Pols, *Stellar Structure and Evolution* (2011), equations (3.37) and (4.21).
-/

@[expose] public section

open PhyslibExt.Astrophysics.WhiteDwarf LaneEmden3 Set Real
namespace LaneEmden3

/-- There is a single positive surface coefficient independent of the constants and
composition of the gas. The quantification covers every regular positive first-zero
Volterra solution, not just the witness constructed from the center. -/
theorem universalMass_of_continuation (forward : ForwardContinuation) :
    ∃ z ω : ℝ, 0 < z ∧ 0 < ω ∧
      (∃ θ : ℝ → ℝ, IsRegularProfile θ z ∧ IsSol z θ ∧
        ω = -(z ^ 2 * derivWithin θ (Icc 0 z) z)) ∧
      ∀ {η : ℝ → ℝ} {b : ℝ}, IsSol b η → 0 < b → η b = 0 →
        (∀ x ∈ Ico 0 b, 0 < η x) → b = z ∧
        ∀ {hc G m ρc : ℝ}, 0 < hc → 0 < G → 0 < m → 0 < ρc →
          enclosedMass η (lengthScale (electronPressureCoeff hc m) G ρc) ρc b =
            √(3 * π) / 2 * ω * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  obtain ⟨θ, z, hθ, hs⟩ := profile_exists_of_continuation forward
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
  obtain ⟨hbz, he⟩ := first_zero_unique hb hθ.radius_pos hη hs hp hθ.positive hz hθ.surface
  subst b
  refine ⟨rfl, ?_⟩
  intro hc G m ρc hhc hG hm hρ
  let a := lengthScale (electronPressureCoeff hc m) G ρc
  have hK : 0 < electronPressureCoeff hc m := by unfold electronPressureCoeff; positivity
  have ha : 0 < a := by unfold a lengthScale; positivity
  have hei : (∫ x in (0 : ℝ)..z, x ^ 2 * η x ^ 3) = ∫ x in (0 : ℝ)..z, x ^ 2 * θ x ^ 3 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change x ^ 2 * η x ^ 3 = x ^ 2 * θ x ^ 3
    rw [he (show x ∈ Icc 0 z by simpa only [uIcc_of_le hθ.radius_pos.le] using hx)]
  calc enclosedMass η a ρc z = enclosedMass θ a ρc z := by
         rw [enclosedMass_eq_dimensionless η ha, enclosedMass_eq_dimensionless θ ha, hei]
       _ = _ := chandrasekharMass_of_regularProfile hθ hhc hG hm hρ

end LaneEmden3

open Set Real LaneEmden3 PhyslibExt.Astrophysics.WhiteDwarf

namespace PhyslibExt.Astrophysics.WhiteDwarf

private theorem continuation : ForwardContinuation := by
  intro t ht u v
  obtain ⟨f, g, hf, hg, hright, hinterior, _⟩ := LaneEmden3Cont.global_continuation t u v ht
  refine ⟨f, g, hf, hg, ?_⟩
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hp
  · exact hright t le_rfl
  · exact ⟨(hinterior x hp).1.hasDerivWithinAt, (hinterior x hp).2.hasDerivWithinAt⟩

/-- The regular, first-zero index-three solution is continuously differentiable
on the closed interval, with one-sided derivatives at both ends. -/
theorem exists_smooth_indexThree_profile :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ ∧ ContDiffOn ℝ 1 θ (Icc 0 z) :=
  smoothProfile_exists_of_continuation continuation

/-- The regular normalized index-three star exists up to a positive finite surface,
and it is unique on its physical interval. -/
theorem exists_unique_indexThree_profile :
    ∃ (θ : ℝ → ℝ) (z : ℝ), IsRegularProfile θ z ∧ IsSol z θ ∧
      ∀ {η : ℝ → ℝ} {b : ℝ}, IsSol b η → 0 < b → η b = 0 →
        (∀ x ∈ Ico 0 b, 0 < η x) → b = z ∧ EqOn η θ (Icc 0 b) := by
  obtain ⟨θ, z, h, hs⟩ := profile_exists_of_continuation continuation
  exact ⟨θ, z, h, hs, fun hη hb hz hp => first_zero_unique hb h.radius_pos hη hs hp h.positive
    hz h.surface⟩

/-- **Chandrasekhar mass of the ideal index-three white dwarf.** There is a normalized
surface radius and a strictly positive Lane–Emden mass coefficient. For every positive
central density and composition, every normalized, positive, first-zero profile has the
same surface mass given by the dimensional formula. No solution, existence, uniqueness
or numerical table is supplied as a hypothesis. This is the ultra-relativistic model. -/
theorem chandrasekharMass :
    ∃ z ω : ℝ, 0 < z ∧ 0 < ω ∧
      (∃ θ : ℝ → ℝ, IsRegularProfile θ z ∧ IsSol z θ ∧
        ω = -(z ^ 2 * derivWithin θ (Icc 0 z) z)) ∧
      ∀ {η : ℝ → ℝ} {b : ℝ}, IsSol b η → 0 < b → η b = 0 →
        (∀ x ∈ Ico 0 b, 0 < η x) → b = z ∧
        ∀ {hc G m ρc : ℝ}, 0 < hc → 0 < G → 0 < m → 0 < ρc →
          enclosedMass η (lengthScale (electronPressureCoeff hc m) G ρc) ρc b =
            √(3 * π) / 2 * ω * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 :=
  universalMass_of_continuation continuation

end PhyslibExt.Astrophysics.WhiteDwarf

end
