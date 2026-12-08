/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimDerivedMilnor

/-!
# Actual zero endpoints of the native Milnor row

When every actual coefficient of an inverse tower is zero, native product
projections make its chosen product zero. The original monic limit-to-
product map and original epic R1lim quotient then make both chosen
Milnor endpoint objects zero.

These are consequences of the original operators and native universal
properties, without assuming exactness of inverse limit or selecting
zero endpoint isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorZeroEndpoints

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

theorem product_isZero (A : ℕᵒᵖ ⥤ C) (hA : ∀ n : ℕ, IsZero (A.obj (op n))) :
    IsZero (sequentialProduct A) := by
  rw [IsZero.iff_id_eq_zero]
  apply Pi.hom_ext
  intro n
  exact (hA n).eq_of_tgt _ _

section Limits

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

theorem limit_isZero (A : ℕᵒᵖ ⥤ C) (hA : ∀ n : ℕ, IsZero (A.obj (op n))) : IsZero (limit A) :=
  IsZero.of_mono_eq_zero (sequentialLimitToProduct A) ((product_isZero A hA).eq_of_tgt _ _)

end Limits

section Derived

variable [EnoughInjectives C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

theorem derivedOne_isZero (A : ℕᵒᵖ ⥤ C) (hA : ∀ n : ℕ, IsZero (A.obj (op n))) :
    IsZero (SequentialCoefficient.derivedOne.obj A) :=
  IsZero.of_epi_eq_zero (sequentialRightDerivedOneπ A) ((product_isZero A hA).eq_of_src _ _)

end Derived

end CochainComplex.SequentialMilnorZeroEndpoints
