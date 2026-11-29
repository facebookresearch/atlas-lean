/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.TotallyRamifiedMeetMaximalUnramified

/-!
# Tests for a totally ramified extension meeting the maximal unramified extension in the base

An element of a totally ramified extension lying in the maximal unramified subextension comes
from the base, and so does an element of a totally ramified extension lying in a finite
unramified one.
-/

open IsLocalRing IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- An element of a totally ramified `L` in the maximal unramified subextension lies in `K`. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L) {x : Ω}
    (hxL : x ∈ L) (hxU : x ∈ maximalUnramifiedSubextension A K Ω) :
    x ∈ (⊥ : IntermediateField K Ω) := by
  rw [← inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank hD hF hL]
  exact ⟨hxL, hxU⟩

/-- A finite unramified `E` meets a totally ramified `L` inside the meet with the maximal
unramified subextension. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L E : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L)
    (hE : IsFiniteUnramified A E) : L ⊓ E = ⊥ :=
  le_bot_iff.mp <| (inf_le_inf_left L (le_maximalUnramifiedSubextension hE)).trans
    (inf_maximalUnramifiedSubextension_eq_bot_of_ramificationIdx_eq_finrank hD hF hL).le
