/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointChoice

/-!
# Client: compatibility of the actual and iterated/horn underlying free pointed space adjunctions

The Hom bijections, units and counits of the two ordinary free pointed space adjunctions on the
underlying categories of the native derived self-enrichments are compared at arbitrary localized
objects and on original pointed maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointChoiceClient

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

/-- At arbitrary localized objects, the iterated/horn Hom bijection of a compared point is the
actual Hom bijection of the point. -/
example (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{0, 0}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv X Y
        (hornPointHom X Y (p ≫ hornChoiceMap (derivedBasepoint.obj X) Y)))
      (underlyingBasepointAdjunction.homEquiv X Y (actualPointHom X Y p)) :=
  hornUnderlyingBasepointAdjunction_homEquiv_choice_point X Y p

/-- On the point of an original pointed map read through the left comparison, both Hom
bijections give the projected original adjunct followed by the right comparison. -/
example {X₀ : CGWH.{0, 0}} {Y₀ : PointedCGWH.{0, 0}}
    (f : (Under.costar CGWH.point).obj X₀ ⟶ Y₀) :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj ((π).obj Y₀))
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj X₀) ((π).obj Y₀)
        (hornPointHom _ _ ((((π).map (MonoidalClosed.curry' f) ≫
          ((originalToDerived cofibrantReplacement fibrantReplacement
            selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj X₀))).app Y₀) ≫
          (derivedSelfHom.map (α X₀).op).app ((π).obj Y₀)) ≫
            hornChoiceMap (derivedBasepoint.obj ((πC).obj X₀)) ((π).obj Y₀))))
      ((πC).map (basepointAdjunction.homEquiv X₀ Y₀ f) ≫ β Y₀) := by
  refine (hornUnderlyingBasepointAdjunction_homEquiv_choice_point _ _ _).trans ?_
  exact (underlyingBasepointAdjunction_homEquiv_point _ _ _).trans
    (localizedPointHomTransport_original f)

/-- The actual Hom bijection of a horn point carried back by the inverse comparison is the horn
Hom bijection. -/
example (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{0, 0}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (underlyingBasepointAdjunction.homEquiv X Y
        (actualPointHom X Y (p ≫ hornChoiceInverseMap (derivedBasepoint.obj X) Y)))
      (hornUnderlyingBasepointAdjunction.homEquiv X Y (hornPointHom X Y p)) :=
  underlyingBasepointAdjunction_homEquiv_inverse_point X Y p

/-- The left functor square is the identity in point coordinates. -/
example (X : HoC) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (hornUnderlyingBasepointIso.{0, 0}.hom.app X) =
      @eId (Ho) _ _ (Ho)
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (derivedBasepoint.obj X) :=
  hornUnderlyingBasepointIso_hom_app X

/-- Every morphism out of the actual derived free pointed space has, after the underlying
enriched comparison, the same Hom-bijection image. -/
example (X : HoC) (Y : Ho) (g : underlyingBasepoint.obj X ⟶ (Y : ActualUnderlying.{0, 0})) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv X Y
        (hornPointHom X Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
          (derivedBasepoint.obj X) Y g ≫ hornChoiceMap (derivedBasepoint.obj X) Y)))
      (underlyingBasepointAdjunction.homEquiv X Y g) :=
  hornUnderlyingBasepointAdjunction_homEquiv_square X Y g

/-- The units agree; on an original space they have the original unit word. -/
example (X₀ : CGWH.{0, 0}) :
    (show (πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)) from
        hornUnderlyingBasepointAdjunction.unit.app ((πC).obj X₀)) ≫
        derivedUnderlyingSpace.map (α X₀) =
      (πC).map (basepointAdjunction.unit.app X₀) ≫ β ((Under.costar CGWH.point).obj X₀) := by
  have units := hornUnderlyingBasepointAdjunction_unit_app_eq.{0, 0} ((πC).obj X₀)
  have actual : @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)))
      (underlyingBasepointAdjunction.{0, 0}.unit.app ((πC).obj X₀))
      (derivedBasepointAdjunction.unit.app ((πC).obj X₀)) :=
    underlyingBasepointAdjunction_unit_app _
  refine (congrArg (· ≫ derivedUnderlyingSpace.map (α X₀)) (units.trans actual)).trans ?_
  exact DerivedAdjunctionCoherence.unit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData X₀

/-- The iterated/horn counit point is the actual counit point followed by the comparison. -/
example (Y : Ho) :
    @Eq (𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{0, 0}.obj
        (op (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)))).obj Y)
      (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y
        (hornUnderlyingBasepointAdjunction.counit.app Y))
      (ordinaryPointEquiv _ _ (derivedBasepointAdjunction.counit.app Y) ≫
        hornChoiceMap (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y) :=
  (hornUnderlyingBasepointAdjunction_counit_point Y).trans
    (congrArg (· ≫ hornChoiceMap (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y)
      (underlyingBasepointAdjunction_counit_app Y))

end PointedCGWHUnderlyingBasepointChoiceClient

end
