/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointAdjunction

/-!
# Client: the free pointed space adjunction on the underlying categories of the derived
self-enrichments

The ordinary adjunctions between the localization of CGWH spaces and the underlying categories of
the actual and iterated/horn derived self-enrichments of pointed CGWH spaces are exercised on
their Hom bijections, units, counits, original pointed maps and the enriched comparison.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointAdjunctionClient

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

/-- Both left adjoints are the derived free pointed space on objects. -/
example (X : HoC) :
    underlyingBasepoint.{0, 0}.obj X = derivedBasepoint.obj X ∧
      hornUnderlyingBasepoint.{0, 0}.obj X = derivedBasepoint.obj X :=
  ⟨rfl, rfl⟩

/-- The unit of the actual adjunction on an original CGWH space, read through the left
comparison, is the projected original unit followed by the right comparison. -/
example (X₀ : CGWH.{0, 0}) :
    underlyingBasepointAdjunction.unit.app ((πC).obj X₀) ≫ derivedUnderlyingSpace.map (α X₀) =
      (πC).map (basepointAdjunction.unit.app X₀) ≫ β ((Under.costar CGWH.point).obj X₀) := by
  rw [underlyingBasepointAdjunction_unit_app]
  exact DerivedAdjunctionCoherence.unit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData X₀

/-- The same for the iterated/horn adjunction. -/
example (X₀ : CGWH.{0, 0}) :
    hornUnderlyingBasepointAdjunction.unit.app ((πC).obj X₀) ≫
        derivedUnderlyingSpace.map (α X₀) =
      (πC).map (basepointAdjunction.unit.app X₀) ≫ β ((Under.costar CGWH.point).obj X₀) := by
  rw [hornUnderlyingBasepointAdjunction_unit_app]
  exact DerivedAdjunctionCoherence.unit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData X₀

/-- The counit of the actual adjunction is the point of the derived counit, and the derived
underlying space of the counit followed by the unit is the identity. -/
example (Y : Ho) :
    localizedPointHomTransport (derivedUnderlyingSpace.obj Y) Y
        (@ForgetEnrichment.homTo (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ Y
          (underlyingBasepointAdjunction.{0, 0}.counit.app Y)) =
      𝟙 (derivedUnderlyingSpace.obj Y) :=
  (congrArg (localizedPointHomTransport (derivedUnderlyingSpace.obj Y) Y)
    (underlyingBasepointAdjunction_counit_app Y)).trans (localizedPointHomTransport_counit Y)

/-- The original curry/adjunct readback of the actual adjunction. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj X₀) ((π).obj Y₀)
        (@ForgetEnrichment.homOf (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
          (((π).map (MonoidalClosed.curry' f) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
            (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀))) =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ :=
  underlyingBasepointAdjunction_original f

/-- A morphism of the iterated/horn underlying category whose point is the actual point of an
original map carried by the enriched comparison has the projected original adjunct as image. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀)
    (g : hornUnderlyingBasepoint.obj ((πC).obj X₀) ⟶ ((π).obj Y₀ : HornUnderlying.{0, 0}))
    (hg : @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility) _ _ g =
      (((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
        (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj X₀)) ((π).obj Y₀)) :
    hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj X₀) ((π).obj Y₀) g =
      (πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀ :=
  (hornUnderlyingBasepointAdjunction_homEquiv _ _ g).trans
    ((congrArg (hornLocalizedPointHomTransport ((πC).obj X₀) ((π).obj Y₀)) hg).trans
      ((hornLocalizedPointHomTransport_choice _ _ _).trans (localizedPointHomTransport_original f)))

/-- The inverse of the actual Hom bijection sends the projected adjunct back to the morphism of
the point of the original map. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    (underlyingBasepointAdjunction.homEquiv ((πC).obj X₀) ((π).obj Y₀)).symm
        ((πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀) =
      @ForgetEnrichment.homOf (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
          (((π).map (MonoidalClosed.curry' f) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
            (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) :=
  (Equiv.symm_apply_eq _).2 (underlyingBasepointAdjunction_original f).symm

/-- The two left adjoints, and the two right adjoints, are related through the underlying enriched
comparison and its inverse. -/
example : hornUnderlyingBasepoint.{0, 0} ≅
    underlyingBasepoint ⋙ hornUnderlyingCategoryEquivalence.functor :=
  hornUnderlyingBasepointIso

example : hornUnderlyingCategoryEquivalence.{0, 0}.inverse ⋙ underlyingUnderlyingSpace ≅
    hornUnderlyingUnderlyingSpace :=
  hornUnderlyingUnderlyingSpaceIso

end PointedCGWHUnderlyingBasepointAdjunctionClient

end
