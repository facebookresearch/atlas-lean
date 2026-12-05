/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointChoice
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The right comparison of the underlying free pointed space adjunctions is a mate

The ordinary free pointed space adjunctions on the underlying categories of the actual and
iterated/horn derived self-enrichments of pointed CGWH spaces are related by a left square:
the iterated/horn left adjoint is the actual left adjoint followed by the underlying enriched
comparison, with identity components. The right comparison from the actual derived underlying
space to the underlying enriched comparison followed by the iterated/horn derived underlying
space also has identity components; its naturality is the agreement of the two inverse
equivalences on maps, through the enriched comparison and the point bijections.

This right comparison is the mate of the left square under the two adjunctions. Consequently
the unit and counit mate equations hold literally: the actual derived unit followed by the
right comparison is the iterated/horn derived unit followed by the image of the left square,
and dually for the counits. No enriched adjunction is asserted.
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

/-- The left square: the iterated/horn left adjoint is the actual left adjoint followed by the
underlying enriched comparison. -/
def basepointLeftSquare :
    TwoSquare (𝟭 HoC) underlyingBasepoint.{u, v} hornUnderlyingBasepoint
      hornUnderlyingCategoryEquivalence.functor :=
  (Functor.leftUnitor _).hom ≫ hornUnderlyingBasepointIso.hom

/-- The left square has identity components. -/
theorem basepointLeftSquare_app (X : HoC) :
    basepointLeftSquare.{u, v}.app X = 𝟙 _ := by
  have h : hornUnderlyingBasepointIso.{u, v}.hom.app X = 𝟙 _ := by
    simp only [hornUnderlyingBasepointIso, hornUnderlyingEquivalence_functorIso,
      ordinaryPointFunctor_choice, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Functor.associator_inv_app, Category.comp_id]
    rfl
  change 𝟙 _ ≫ hornUnderlyingBasepointIso.hom.app X = 𝟙 _
  rw [h]
  exact Category.id_comp _

/-- An object of the actual underlying category as an object of the pointed homotopy category.
This is the object itself; no enrichment occurs in the term. -/
abbrev actualTo (Y : ActualUnderlying.{u, v}) : Ho := Y

/-- The inverse of the iterated/horn equivalence on the underlying enriched comparison of a map,
with its objects given explicitly. -/
abbrev hornInverseComparisonMap {Y₁ Y₂ : ActualUnderlying.{u, v}} (g : Y₁ ⟶ Y₂) :=
  hornUnderlyingEquivalence.inverse.map (X := hornUnderlyingCategoryEquivalence.functor.obj Y₁)
    (Y := hornUnderlyingCategoryEquivalence.functor.obj Y₂)
    (hornUnderlyingCategoryEquivalence.functor.map g)

/-- The two inverse equivalences agree on maps through the underlying enriched comparison. -/
theorem underlyingEquivalence_inverse_map_choice {Y₁ Y₂ : ActualUnderlying.{u, v}}
    (g : Y₁ ⟶ Y₂) :
    @Eq (actualTo Y₁ ⟶ actualTo Y₂)
      (underlyingEquivalence.inverse.map g)
      (hornInverseComparisonMap g) := by
  let p := @ForgetEnrichment.homTo (Ho) (Ho) _ _
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) Y₁ Y₂ g
  have actual : @Eq (actualTo Y₁ ⟶ actualTo Y₂)
      (underlyingEquivalence.inverse.map g)
      ((ordinaryPointEquiv (actualTo Y₁) (actualTo Y₂)).symm p) :=
    underlyingEquivalence_inverse_map g
  have horn : @Eq (actualTo Y₁ ⟶ actualTo Y₂)
      (hornInverseComparisonMap g)
      ((hornOrdinaryPointEquiv (actualTo Y₁) (actualTo Y₂)).symm
        (p ≫ hornChoiceMap (actualTo Y₁) (actualTo Y₂))) :=
    (hornUnderlyingEquivalence_inverse_map'
      (X := hornUnderlyingCategoryEquivalence.functor.obj Y₁)
      (Y := hornUnderlyingCategoryEquivalence.functor.obj Y₂)
      (hornUnderlyingCategoryEquivalence.functor.map g)).trans
      (hornPointEquiv_symm_eq (actualTo Y₁) (actualTo Y₂)
        (p ≫ hornChoiceMap (actualTo Y₁) (actualTo Y₂)))
  have choice : @Eq (actualTo Y₁ ⟶ actualTo Y₂)
      ((hornOrdinaryPointEquiv (actualTo Y₁) (actualTo Y₂)).symm
        (p ≫ hornChoiceMap (actualTo Y₁) (actualTo Y₂)))
      ((ordinaryPointEquiv (actualTo Y₁) (actualTo Y₂)).symm p) := by
    rw [Equiv.symm_apply_eq, ← ordinaryPointEquiv_comp_choice, Equiv.apply_symm_apply]
  exact actual.trans (horn.trans choice).symm

/-- The right comparison, with identity components. -/
def basepointRightComparison :
    TwoSquare underlyingUnderlyingSpace.{u, v} hornUnderlyingCategoryEquivalence.functor (𝟭 HoC)
      hornUnderlyingUnderlyingSpace where
  app Y := 𝟙 (derivedUnderlyingSpace.obj (actualTo Y))
  naturality Y₁ Y₂ g := by
    have e1 : @Eq (derivedUnderlyingSpace.obj (actualTo Y₁) ⟶
        derivedUnderlyingSpace.obj (actualTo Y₂))
        (derivedUnderlyingSpace.map (underlyingEquivalence.inverse.map g) ≫
          𝟙 (derivedUnderlyingSpace.obj (actualTo Y₂)))
        (derivedUnderlyingSpace.map (underlyingEquivalence.inverse.map g)) :=
      Category.comp_id _
    have e2 : @Eq (derivedUnderlyingSpace.obj (actualTo Y₁) ⟶
        derivedUnderlyingSpace.obj (actualTo Y₂))
        (𝟙 (derivedUnderlyingSpace.obj (actualTo Y₁)) ≫
          derivedUnderlyingSpace.map (hornInverseComparisonMap g))
        (derivedUnderlyingSpace.map (hornInverseComparisonMap g)) :=
      Category.id_comp _
    have e3 : @Eq (derivedUnderlyingSpace.obj (actualTo Y₁) ⟶
        derivedUnderlyingSpace.obj (actualTo Y₂))
        (derivedUnderlyingSpace.map (underlyingEquivalence.inverse.map g))
        (derivedUnderlyingSpace.map (hornInverseComparisonMap g)) :=
      congrArg derivedUnderlyingSpace.map (underlyingEquivalence_inverse_map_choice g)
    exact e1.trans (e3.trans e2.symm)

/-- The right comparison is the mate of the left square under the two underlying free pointed
space adjunctions. -/
theorem basepointRightComparison_eq_mate :
    mateEquiv underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
        basepointLeftSquare.{u, v} = basepointRightComparison := by
  apply NatTrans.ext
  funext Y
  have counit := mateEquiv_counit underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
    basepointLeftSquare.{u, v} Y
  rw [basepointLeftSquare_app] at counit
  have counit' := counit.trans (Category.id_comp _)
  have mate : (mateEquiv underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
      basepointLeftSquare.{u, v}).app Y =
        hornUnderlyingBasepointAdjunction.homEquiv _ _
          (hornUnderlyingCategoryEquivalence.functor.map
            (underlyingBasepointAdjunction.counit.app Y)) :=
    ((hornUnderlyingBasepointAdjunction.homEquiv _ _).apply_symm_apply _).symm.trans
      (congrArg (hornUnderlyingBasepointAdjunction.homEquiv _ _)
        ((hornUnderlyingBasepointAdjunction.homEquiv_counit _ _ _).trans counit'))
  rw [mate]
  change @Eq (derivedUnderlyingSpace.obj (underlyingEquivalence.inverse.obj Y) ⟶
      derivedUnderlyingSpace.obj (actualTo Y)) _
    (𝟙 (derivedUnderlyingSpace.obj (actualTo Y)))
  have square := hornUnderlyingBasepointAdjunction_homEquiv_square
    (underlyingUnderlyingSpace.obj Y) (actualTo Y)
    (underlyingBasepointAdjunction.{u, v}.counit.app Y)
  have triangle : @Eq (underlyingUnderlyingSpace.{u, v}.obj Y ⟶ underlyingUnderlyingSpace.obj Y)
      (underlyingBasepointAdjunction.homEquiv _ _ (underlyingBasepointAdjunction.counit.app Y))
      (𝟙 _) :=
    (Adjunction.homEquiv_unit _ _ _ _).trans
      (underlyingBasepointAdjunction.right_triangle_components Y)
  exact square.trans triangle

/-- The unit mate equation: the actual derived unit followed by the right comparison is the
iterated/horn derived unit followed by the image of the left square. -/
theorem basepointRightComparison_unit (X : HoC) :
    (𝟭 HoC).map (underlyingBasepointAdjunction.{u, v}.unit.app X) ≫
        basepointRightComparison.app (underlyingBasepoint.obj X) =
      hornUnderlyingBasepointAdjunction.unit.app X ≫
        hornUnderlyingUnderlyingSpace.map (basepointLeftSquare.app X) := by
  rw [← basepointRightComparison_eq_mate]
  exact unit_mateEquiv underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
    basepointLeftSquare X

/-- The counit mate equation: the iterated/horn left adjoint of the right comparison followed by
the iterated/horn counit is the left square followed by the comparison of the actual counit. -/
theorem basepointRightComparison_counit (Y : ActualUnderlying.{u, v}) :
    hornUnderlyingBasepoint.map (basepointRightComparison.app Y) ≫
        hornUnderlyingBasepointAdjunction.counit.app
          (hornUnderlyingCategoryEquivalence.functor.obj Y) =
      basepointLeftSquare.app (underlyingUnderlyingSpace.obj Y) ≫
        hornUnderlyingCategoryEquivalence.functor.map
          (underlyingBasepointAdjunction.counit.app Y) := by
  rw [← basepointRightComparison_eq_mate]
  exact mateEquiv_counit underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
    basepointLeftSquare Y

end PointedCGWH
