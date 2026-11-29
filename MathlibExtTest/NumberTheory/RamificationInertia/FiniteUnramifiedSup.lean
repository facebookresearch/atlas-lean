/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.FiniteUnramifiedSup

/-!
# Tests for composita of finite unramified extensions

Composita of three finite unramified extensions, and of a finite unramified extension with
itself.
-/

open IsLocalRing IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A] [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Three finite unramified extensions have a finite unramified compositum. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {E₁ E₂ E₃ : IntermediateField K Ω} (h₁ : IsFiniteUnramified A E₁)
    (h₂ : IsFiniteUnramified A E₂) (h₃ : IsFiniteUnramified A E₃) :
    IsFiniteUnramified A (E₁ ⊔ E₂ ⊔ E₃) :=
  (h₁.sup hD hF h₂).sup hD hF h₃

/-- The compositum of a finite unramified extension with itself is the extension. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {E : IntermediateField K Ω} (h : IsFiniteUnramified A E) : IsFiniteUnramified A (E ⊔ E) :=
  h.sup hD hF h
