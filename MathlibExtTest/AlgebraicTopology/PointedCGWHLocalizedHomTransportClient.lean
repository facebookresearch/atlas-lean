/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHLocalizedHomTransport

/-!
# Client: transport of points along the derived free pointed space adjunction

The transports of points of the actual and iterated/horn derived self-enriched Homs along the
chosen derived free pointed space adjunction are exercised on original pointed maps, on the
derived unit and counit, through the enriched comparison and its inverse, and in both variables.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHLocalizedHomTransportClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The left comparison at an original CGWH space. -/
abbrev α (X₀ : CGWH.{0, 0}) :=
  (DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app X₀

/-- The right comparison at an original pointed CGWH space. -/
abbrev β (Y₀ : PointedCGWH.{0, 0}) :=
  (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₀

/-- The original curry readback of the actual transport. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    localizedPointHomTransport ((πC).obj X₀) ((π).obj Y₀)
        (((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ :=
  localizedPointHomTransport_original f

/-- The same point carried to the iterated/horn derived self-enrichment has the same horn
transport. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    hornLocalizedPointHomTransport ((πC).obj X₀) ((π).obj Y₀)
        ((((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) ≫
            hornChoiceMap (derivedBasepoint.obj ((πC).obj X₀)) ((π).obj Y₀)) =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ :=
  (hornLocalizedPointHomTransport_choice _ _ _).trans (localizedPointHomTransport_original f)

/-- The enriched unit is sent to the derived unit, which on an original space has the original
unit word. -/
example (X₀ : CGWH.{0, 0}) :
    localizedPointHomTransport ((πC).obj X₀) (derivedBasepoint.obj ((πC).obj X₀))
          (@eId (Ho) _ _ (Ho)
            (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
            (derivedBasepoint.obj ((πC).obj X₀))) ≫ derivedUnderlyingSpace.map (α X₀) =
      (πC).map (basepointAdjunction.unit.app X₀) ≫ β ((Under.costar CGWH.point).obj X₀) :=
  localizedPointHomTransport_eId_original X₀

/-- The point of the derived counit is sent to the identity. -/
example (Y : Ho) :
    localizedPointHomTransport (derivedUnderlyingSpace.obj Y) Y
        (ordinaryPointEquiv _ _ (derivedBasepointAdjunction.counit.app Y)) =
      𝟙 (derivedUnderlyingSpace.{0, 0}.obj Y) :=
  localizedPointHomTransport_counit Y

/-- Naturality in an original pointed target map, on the original readback. -/
example {X₀ : CGWH.{0, 0}} {Y₀ Y₁ : PointedCGWH.{0, 0}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) (g : Y₀ ⟶ Y₁) :
    localizedPointHomTransport ((πC).obj X₀) ((π).obj Y₁)
        ((((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) ≫
            (derivedSelfHom.obj (op (derivedBasepoint.obj ((πC).obj X₀)))).map ((π).map g)) =
      ((πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀) ≫
        derivedUnderlyingSpace.map ((π).map g) :=
  (localizedPointHomTransport_naturality_target _ _ _).trans
    (congrArg (· ≫ derivedUnderlyingSpace.map ((π).map g)) (localizedPointHomTransport_original f))

/-- Naturality in an original unpointed source map, on the original readback. -/
example {X₀ X₁ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}} (a : X₁ ⟶ X₀)
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    localizedPointHomTransport ((πC).obj X₁) ((π).obj Y₀)
        ((((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) ≫
            (derivedSelfHom.map (derivedBasepoint.map ((πC).map a)).op).app ((π).obj Y₀)) =
      (πC).map a ≫ (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ :=
  (localizedPointHomTransport_naturality_source _ _ _).trans
    (congrArg ((πC).map a ≫ ·) (localizedPointHomTransport_original f))

/-- The iterated/horn point of an original map, carried back by the inverse comparison and read
through the left comparison, has the projected original adjunct as transport. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}} (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.obj (op (derivedBasepoint.obj ((πC).obj X₀)))).obj
      ((π).obj Y₀))
    (hp : p ≫ hornChoiceInverseMap (derivedBasepoint.obj ((πC).obj X₀)) ((π).obj Y₀) =
      ((π).map (MonoidalClosed.curry' f) ≫
      ((originalToDerived cofibrantReplacement fibrantReplacement
        selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) :
    hornLocalizedPointHomTransport ((πC).obj X₀) ((π).obj Y₀) p =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ := by
  rw [← localizedPointHomTransport_inverse, hp]
  exact localizedPointHomTransport_original f

end PointedCGWHLocalizedHomTransportClient

end
