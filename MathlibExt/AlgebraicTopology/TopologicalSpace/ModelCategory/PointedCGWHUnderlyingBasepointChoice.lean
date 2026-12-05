/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointAdjunction

/-!
# Compatibility of the actual and iterated/horn underlying free pointed space adjunctions

The ordinary free pointed space adjunctions on the underlying categories of the actual and the
iterated/horn derived self-enrichments of pointed CGWH spaces have Hom bijections with values in
the same Hom sets `X ⟶ R'Y` of the localization of CGWH spaces, where `R'` is the derived
underlying space. Both are stated here with those values.

On points, the iterated/horn Hom bijection of the point carried by the enriched comparison is the
actual Hom bijection of the point; equivalently, through the left functor square and the
underlying enriched comparison, it agrees with the actual Hom bijection on every morphism out of
the actual derived free pointed space. The two units agree, and the iterated/horn counit point is
the actual counit point followed by the enriched comparison.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- A point of the actual derived self-enriched Hom as a morphism of the actual underlying
category out of the derived free pointed space. -/
abbrev actualPointHom (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    underlyingBasepoint.obj X ⟶ (Y : ActualUnderlying.{u, v}) :=
  @ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _ p

/-- A point of the iterated/horn derived self-enriched Hom as a morphism of the iterated/horn
underlying category out of the derived free pointed space. -/
abbrev hornPointHom (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    hornUnderlyingBasepoint.obj X ⟶ (Y : HornUnderlying.{u, v}) :=
  @ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    _ _ p

/-- The actual Hom bijection on a point, with values in `X ⟶ R'Y`. -/
theorem underlyingBasepointAdjunction_homEquiv_point (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (underlyingBasepointAdjunction.homEquiv X Y (actualPointHom X Y p))
      (localizedPointHomTransport X Y p) :=
  underlyingBasepointAdjunction_homEquiv X Y _

/-- The iterated/horn Hom bijection on a point, with values in `X ⟶ R'Y`. -/
theorem hornUnderlyingBasepointAdjunction_homEquiv_point (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv X Y (hornPointHom X Y p))
      (hornLocalizedPointHomTransport X Y p) :=
  hornUnderlyingBasepointAdjunction_homEquiv X Y _

/-- The iterated/horn Hom bijection of the point carried by the enriched comparison is the
actual Hom bijection of the point, in `X ⟶ R'Y`. -/
theorem hornUnderlyingBasepointAdjunction_homEquiv_choice_point (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv X Y
        (hornPointHom X Y (p ≫ hornChoiceMap (derivedBasepoint.obj X) Y)))
      (underlyingBasepointAdjunction.homEquiv X Y (actualPointHom X Y p)) := by
  have horn := hornUnderlyingBasepointAdjunction_homEquiv_point X Y (p ≫ hornChoiceMap _ _)
  have choice := hornLocalizedPointHomTransport_choice X Y p
  have actual := underlyingBasepointAdjunction_homEquiv_point X Y p
  exact (horn.trans choice).trans actual.symm

/-- The actual Hom bijection of the point carried back by the inverse comparison is the
iterated/horn Hom bijection of the point, in `X ⟶ R'Y`. -/
theorem underlyingBasepointAdjunction_homEquiv_inverse_point (X : HoC) (Y : Ho)
    (p : 𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (derivedBasepoint.obj X))).obj Y) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (underlyingBasepointAdjunction.homEquiv X Y
        (actualPointHom X Y (p ≫ hornChoiceInverseMap (derivedBasepoint.obj X) Y)))
      (hornUnderlyingBasepointAdjunction.homEquiv X Y (hornPointHom X Y p)) := by
  have actual := underlyingBasepointAdjunction_homEquiv_point X Y (p ≫ hornChoiceInverseMap _ _)
  have inverse := localizedPointHomTransport_inverse X Y p
  have horn := hornUnderlyingBasepointAdjunction_homEquiv_point X Y p
  exact (actual.trans inverse).trans horn.symm

/-- The underlying enriched comparison on a morphism of the actual underlying category is the
point followed by the enriched comparison. -/
theorem hornUnderlyingCategoryEquivalence_functor_map_homTo (X Y : ActualUnderlying.{u, v})
    (g : X ⟶ Y) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (hornUnderlyingCategoryEquivalence.functor.map g) =
      @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) X Y g ≫
          hornChoiceMap X Y :=
  rfl

/-- The left functor square has identity components. -/
theorem hornUnderlyingBasepointIso_hom_app (X : HoC) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (hornUnderlyingBasepointIso.{u, v}.hom.app X) =
      @eId (Ho) _ _ (Ho)
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (derivedBasepoint.obj X) := by
  have h : hornUnderlyingBasepointIso.{u, v}.hom.app X = 𝟙 _ := by
    simp only [hornUnderlyingBasepointIso, hornUnderlyingEquivalence_functorIso,
      ordinaryPointFunctor_choice, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.associator_inv_app, Category.comp_id]
    rfl
  rw [h]
  exact @ForgetEnrichment.homTo_id (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility) _

/-- Through the left functor square and the underlying enriched comparison, the iterated/horn Hom
bijection agrees with the actual Hom bijection on every morphism out of the actual derived free
pointed space, in `X ⟶ R'Y`. -/
theorem hornUnderlyingBasepointAdjunction_homEquiv_square (X : HoC) (Y : Ho)
    (g : underlyingBasepoint.obj X ⟶ (Y : ActualUnderlying.{u, v})) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv X Y
        (hornPointHom X Y (@ForgetEnrichment.homTo (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
          (derivedBasepoint.obj X) Y g ≫ hornChoiceMap (derivedBasepoint.obj X) Y)))
      (underlyingBasepointAdjunction.homEquiv X Y g) :=
  hornUnderlyingBasepointAdjunction_homEquiv_choice_point X Y _

/-- The two units agree, both being the derived unit. -/
theorem hornUnderlyingBasepointAdjunction_unit_app_eq (X : HoC) :
    @Eq (X ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj X))
      (hornUnderlyingBasepointAdjunction.{u, v}.unit.app X)
      (underlyingBasepointAdjunction.unit.app X) := by
  have horn : @Eq (X ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj X))
      (hornUnderlyingBasepointAdjunction.{u, v}.unit.app X)
      (derivedBasepointAdjunction.unit.app X) :=
    hornUnderlyingBasepointAdjunction_unit_app.{u, v} X
  have actual : @Eq (X ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj X))
      (underlyingBasepointAdjunction.{u, v}.unit.app X)
      (derivedBasepointAdjunction.unit.app X) :=
    underlyingBasepointAdjunction_unit_app.{u, v} X
  exact horn.trans actual.symm

/-- The iterated/horn counit point is the actual counit point followed by the enriched
comparison. -/
theorem hornUnderlyingBasepointAdjunction_counit_point (Y : Ho) :
    @Eq (𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj
        (op (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)))).obj Y)
      (@ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y
        (hornUnderlyingBasepointAdjunction.counit.app Y))
      (@ForgetEnrichment.homTo (Ho) (Ho) _ _
          (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
          (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y
          (underlyingBasepointAdjunction.counit.app Y) ≫
        hornChoiceMap (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y) := by
  have horn := hornUnderlyingBasepointAdjunction_counit_app.{u, v} Y
  have actual := underlyingBasepointAdjunction_counit_app.{u, v} Y
  have choice := ordinaryPointEquiv_comp_choice.{u, v}
    (derivedBasepointAdjunction.counit.app Y)
  refine horn.trans (choice.symm.trans ?_)
  exact congrArg (· ≫ hornChoiceMap (derivedBasepoint.obj (derivedUnderlyingSpace.obj Y)) Y)
    actual.symm

end PointedCGWH
