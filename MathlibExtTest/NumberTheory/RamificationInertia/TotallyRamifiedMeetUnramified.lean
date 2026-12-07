/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.TotallyRamifiedMeetUnramified

/-!
# Tests for a totally ramified and an unramified extension meeting in the base

An intermediate field that is both totally ramified and finite unramified is the base, and the
intersection is symmetric in the two fields.
-/

open IsLocalRing IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- A totally ramified finite unramified intermediate field is the base. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L)
    (hL' : IsFiniteUnramified A L) : L = ⊥ := by
  simpa using inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified hD hF hL hL'

/-- The unramified field may come first. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {L M : IntermediateField K Ω} [FiniteDimensional K L]
    (hL : (maximalIdeal (integralClosure A L)).ramificationIdx A = Module.finrank K L)
    (hM : IsFiniteUnramified A M) : M ⊓ L = ⊥ := by
  rw [inf_comm]
  exact inf_eq_bot_of_ramificationIdx_eq_finrank_of_isFiniteUnramified hD hF hL hM
