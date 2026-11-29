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

open IntermediateField

variable {A K Ω : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

/-- Three finite unramified extensions have a finite unramified compositum. -/
example {E₁ E₂ E₃ : IntermediateField K Ω} [IsDiscreteValuationRing (integralClosure A E₂)]
    [Module.Finite A (integralClosure A E₂)] [IsDiscreteValuationRing (integralClosure A E₃)]
    [Module.Finite A (integralClosure A E₃)] (h₁ : IsFiniteUnramified A E₁)
    (h₂ : IsFiniteUnramified A E₂) (h₃ : IsFiniteUnramified A E₃) :
    IsFiniteUnramified A (E₁ ⊔ E₂ ⊔ E₃) :=
  (h₁.sup h₂).sup h₃

/-- The compositum of a finite unramified extension with itself is finite unramified, when the
integral closure of `A` in every finite intermediate field is a discrete valuation ring and a
finite `A`-module. -/
example (hD : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      IsDiscreteValuationRing (integralClosure A E))
    (hF : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E],
      Module.Finite A (integralClosure A E))
    {E : IntermediateField K Ω} (h : IsFiniteUnramified A E) : IsFiniteUnramified A (E ⊔ E) := by
  have := h.1
  have := hD E
  have := hF E
  exact h.sup h
