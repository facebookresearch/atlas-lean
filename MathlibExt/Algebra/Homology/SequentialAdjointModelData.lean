/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdjointInjectiveModels
public import MathlibExt.Algebra.Homology.AbelianInverseSystemDerivedLimit
public import MathlibExt.Algebra.Homology.AbelianInverseSystemCoefficients
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Actual adjoint model data for coefficient systems and inverse limit

The constant system functor is exact by native pointwise finite limits and
colimits. Its original native adjunction with inverse limit consequently
earns K-injective and injective-degree transport through strict inverse
limit. An exact left coefficient adjoint is also exact on the actual system
category; native whiskering gives its original pointwise adjunction.

These two actual adjunctions provide the model data for derived coefficient
transport. The native ordinary coefficient-limit comparison is earned from
the right adjoint's limit preservation, rather than supplied as an output
isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialAdjointModelData

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D]

abbrev Sys := ℕᵒᵖ ⥤ C
abbrev constant : C ⥤ Sys (C := C) := Functor.const ℕᵒᵖ

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits

abbrev limitFunctor : Sys (C := C) ⥤ C := lim (J := ℕᵒᵖ) (C := C)

/-- Native pointwise finite limits give exactness of the original constant
diagram functor on the limit side. -/
theorem constant_preservesFiniteLimits : PreservesFiniteLimits (constant (C := C)) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits (𝟭 C)
    infer_instance)

theorem constant_preservesFiniteColimits : PreservesFiniteColimits (constant (C := C)) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits (𝟭 C)
    infer_instance)

local instance : PreservesFiniteLimits (constant (C := C)) := constant_preservesFiniteLimits
local instance : PreservesFiniteColimits (constant (C := C)) := constant_preservesFiniteColimits

def limitAdjunction : constant (C := C) ⊣ limitFunctor (C := C) := constLimAdj

/-- Strict inverse limit takes an actual system K-injective to an actual
coefficient K-injective by its exact left constant adjoint. -/
theorem limit_isKInjective (I : CochainComplex (Sys (C := C)) ℤ) [I.IsKInjective] :
    (((limitFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective :=
  AdjointKInjectiveTransport.map_isKInjective (limitAdjunction (C := C)) I

theorem limit_degree_injective (I : CochainComplex (Sys (C := C)) ℤ)
    [∀ i : ℤ, Injective (I.X i)] (i : ℤ) :
    Injective ((((limitFunctor (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X i) :=
  AdjointKInjectiveTransport.map_degree_injective (limitAdjunction (C := C)) I i

variable {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

abbrev systems := AbelianInverseSystemCoefficients.systems F
abbrev leftSystems := AbelianInverseSystemCoefficients.systems L

local instance : PreservesFiniteLimits (leftSystems (L := L)) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits (((evaluation ℕᵒᵖ D).obj n) ⋙ L)
    infer_instance)
local instance : PreservesFiniteColimits (leftSystems (L := L)) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits (((evaluation ℕᵒᵖ D).obj n) ⋙ L)
    infer_instance)

def systemsAdjunction : leftSystems (L := L) ⊣ systems (F := F) :=
  Adjunction.whiskerRight ℕᵒᵖ adj

/-- The actual pointwise coefficient image is K-injective through the
original native whiskered adjunction and exact pointwise left coefficients. -/
theorem systems_isKInjective (I : CochainComplex (Sys (C := C)) ℤ) [I.IsKInjective] :
    (((systems (F := F)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective :=
  AdjointKInjectiveTransport.map_isKInjective (systemsAdjunction adj) I

theorem systems_degree_injective (I : CochainComplex (Sys (C := C)) ℤ)
    [∀ i : ℤ, Injective (I.X i)] (i : ℤ) :
    Injective ((((systems (F := F)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X i) :=
  AdjointKInjectiveTransport.map_degree_injective (systemsAdjunction adj) I i

local instance : F.IsRightAdjoint := adj.isRightAdjoint

/-- This is the original native limit.post isomorphism earned from the
ordinary right adjoint, with no exactness requirement on F. -/
def limitIso : limitFunctor (C := C) ⋙ F ≅ systems (F := F) ⋙ limitFunctor (C := D) :=
  preservesLimitNatIso F

@[simp]
theorem limitIso_hom_app (A : Sys (C := C)) : (limitIso adj).hom.app A = limit.post A F := rfl

end CochainComplex.SequentialAdjointModelData
