/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedShifts
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Connecting-map naturality of the unbounded coefficient comparison

The earned integer-shift square gives an actual native triangle morphism
between the two coefficient-limit images of a derived system triangle.
Its three components are the original fully localized comparison maps.
Every native homological functor consequently has the original connecting
map naturality square on those mapped triangles.

Countable product preservation makes this actual triangle morphism an
isomorphism. The connecting-map formula itself needs only the earlier
exact-coefficient and unit hypotheses. It does not assert distinguishedness
of arbitrary mapped triangles or assume a desired boundary equality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitDerivedConnectingMaps

universe uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits F
local instance : (UnboundedExactLimitCoefficientDescent.left F).CommShift ℤ :=
  ExactLimitDerivedShifts.leftCommShift F
local instance : (UnboundedExactLimitCoefficientDescent.right F).CommShift ℤ :=
  ExactLimitDerivedShifts.rightCommShift F

/-- The original comparison components and earned native shift square
give the actual third-arrow triangle condition. -/
def triangleMap (T : Triangle (DerivedCategory (ℕᵒᵖ ⥤ C))) :
    (UnboundedExactLimitCoefficientDescent.left F).mapTriangle.obj T ⟶
      (UnboundedExactLimitCoefficientDescent.right F).mapTriangle.obj T where
  hom₁ := (UnboundedExactLimitCoefficientDescent.comparison F).app T.obj₁
  hom₂ := (UnboundedExactLimitCoefficientDescent.comparison F).app T.obj₂
  hom₃ := (UnboundedExactLimitCoefficientDescent.comparison F).app T.obj₃
  comm₁ := (UnboundedExactLimitCoefficientDescent.comparison F).naturality T.mor₁
  comm₂ := (UnboundedExactLimitCoefficientDescent.comparison F).naturality T.mor₂
  comm₃ := by
    dsimp only [Functor.mapTriangle]
    simp only [Category.assoc]
    rw [ExactLimitDerivedShifts.comparison_shift,
      (UnboundedExactLimitCoefficientDescent.comparison F).naturality_assoc]

@[reassoc]
theorem homologySequence_naturality {A : Type uA} [Category.{vA} A] [Abelian A]
    (H : DerivedCategory D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
    (T : Triangle (DerivedCategory (ℕᵒᵖ ⥤ C))) (i j : ℤ) (h : i + 1 = j) :
    (H.shift i).map (triangleMap F T).hom₃ ≫
        H.homologySequenceδ ((UnboundedExactLimitCoefficientDescent.right F).mapTriangle.obj T) i j h =
      H.homologySequenceδ ((UnboundedExactLimitCoefficientDescent.left F).mapTriangle.obj T) i j h ≫
        (H.shift j).map (triangleMap F T).hom₁ :=
  H.homologySequenceδ_naturality (triangleMap F T) i j h

section Products

variable [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F]

/-- The isomorphism is earned from actual product preservation and has
the same original comparison component at all three triangle objects. -/
def triangleIso (T : Triangle (DerivedCategory (ℕᵒᵖ ⥤ C))) :
    (UnboundedExactLimitCoefficientDescent.left F).mapTriangle.obj T ≅
      (UnboundedExactLimitCoefficientDescent.right F).mapTriangle.obj T :=
  Triangle.isoMk _ _
    ((UnboundedExactLimitCoefficientDescent.comparisonIso F).app T.obj₁)
    ((UnboundedExactLimitCoefficientDescent.comparisonIso F).app T.obj₂)
    ((UnboundedExactLimitCoefficientDescent.comparisonIso F).app T.obj₃)
    (triangleMap F T).comm₁ (triangleMap F T).comm₂ (triangleMap F T).comm₃

@[simp]
theorem triangleIso_hom (T : Triangle (DerivedCategory (ℕᵒᵖ ⥤ C))) :
    (triangleIso F T).hom = triangleMap F T := by
  ext <;> rfl

end Products

end CochainComplex.ExactLimitDerivedConnectingMaps
