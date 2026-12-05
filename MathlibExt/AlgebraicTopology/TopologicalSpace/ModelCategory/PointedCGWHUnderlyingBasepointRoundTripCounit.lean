/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTrip

/-!
# Round-trip counits and mixed triangles for the underlying free pointed space adjunctions

For the round trips of the forward and reverse mate squares between the actual and iterated/horn
underlying free pointed space adjunctions:

* the underlying enriched comparison followed by its inverse is literally the identity on the
  maps of the actual underlying category, and dually; so the round-trip targets act trivially;
* the round-trip counit mate equations hold with the literal actual (respectively iterated/horn)
  derived counit;
* the mixed unit/counit triangles: at every object of the actual underlying category, the
  iterated/horn derived unit followed by the iterated/horn derived underlying space of the
  compared actual counit is the identity of the derived underlying space, and dually. The
  compared counit is typed out of the iterated/horn derived free pointed space, with the same
  point as the underlying enriched comparison of the actual counit.

No enrichment structures or replacement records are compared, and no enriched adjunction is
asserted.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The underlying enriched comparison followed by its inverse is the identity on maps of the
actual underlying category. -/
theorem hornUnderlyingCategoryEquivalence_functor_inverse_map {Y₁ Y₂ : ActualUnderlying.{u, v}}
    (g : Y₁ ⟶ Y₂) :
    @Eq (Y₁ ⟶ Y₂)
      ((hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        g) g := by
  let p := @ForgetEnrichment.homTo (Ho) (Ho) _ _
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) Y₁ Y₂ g
  have points : @Eq (𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj (op (actualTo Y₁))).obj (actualTo Y₂))
      ((p ≫ hornChoiceMap (actualTo Y₁) (actualTo Y₂)) ≫
        hornChoiceInverseMap (actualTo Y₁) (actualTo Y₂)) p :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
      (hornChoiceMap_inverseMap (actualTo Y₁) (actualTo Y₂))).trans (Category.comp_id p))
  exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
    (actualTo Y₁) (actualTo Y₂)) points

/-- The inverse comparison followed by the underlying enriched comparison is the identity on
maps of the iterated/horn underlying category. -/
theorem hornUnderlyingCategoryEquivalence_inverse_functor_map {Y₁ Y₂ : HornUnderlying.{u, v}}
    (g : Y₁ ⟶ Y₂) :
    @Eq (Y₁ ⟶ Y₂)
      ((hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        g) g := by
  let p := @ForgetEnrichment.homTo (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    Y₁ Y₂ g
  have points : @Eq (𝟙_ (Ho) ⟶ (hornDerivedSelfHom.{u, v}.obj (op (hornTo Y₁))).obj (hornTo Y₂))
      ((p ≫ hornChoiceInverseMap (hornTo Y₁) (hornTo Y₂)) ≫
        hornChoiceMap (hornTo Y₁) (hornTo Y₂)) p :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
      (hornChoiceInverseMap_map (hornTo Y₁) (hornTo Y₂))).trans (Category.comp_id p))
  exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    (hornTo Y₁) (hornTo Y₂)) points

/-- The counit mate equation of the round trip from the actual adjunction, with the literal
actual derived counit. -/
theorem basepointRoundTrip_counit (Y : ActualUnderlying.{u, v}) :
    underlyingBasepoint.map
        ((basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app Y) ≫
      underlyingBasepointAdjunction.counit.app
        ((hornUnderlyingCategoryEquivalence.functor ⋙
          hornUnderlyingCategoryEquivalence.inverse).obj Y) =
    (basepointLeftSquare ≫ₕ basepointLeftSquareInverse).app (underlyingUnderlyingSpace.obj Y) ≫
      (hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        (underlyingBasepointAdjunction.counit.app Y) := by
  rw [← basepointRightRoundTrip_eq_mate]
  exact mateEquiv_counit underlyingBasepointAdjunction underlyingBasepointAdjunction _ Y

/-- The counit mate equation of the round trip from the iterated/horn adjunction, with the
literal iterated/horn derived counit. -/
theorem basepointRoundTripInverse_counit (Y : HornUnderlying.{u, v}) :
    hornUnderlyingBasepoint.map
        ((basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app Y) ≫
      hornUnderlyingBasepointAdjunction.counit.app
        ((hornUnderlyingCategoryEquivalence.inverse ⋙
          hornUnderlyingCategoryEquivalence.functor).obj Y) =
    (basepointLeftSquareInverse ≫ₕ basepointLeftSquare).app
        (hornUnderlyingUnderlyingSpace.obj Y) ≫
      (hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        (hornUnderlyingBasepointAdjunction.counit.app Y) := by
  rw [← basepointRightRoundTripInverse_eq_mate]
  exact mateEquiv_counit hornUnderlyingBasepointAdjunction hornUnderlyingBasepointAdjunction _ Y

/-- The unit mate equation of the round trip from the iterated/horn adjunction, with the literal
iterated/horn derived unit. -/
theorem basepointRoundTripInverse_unit (X : HoC) :
    (𝟭 HoC ⋙ 𝟭 HoC).map (hornUnderlyingBasepointAdjunction.{u, v}.unit.app X) ≫
        (basepointRightComparisonInverse ≫ᵥ basepointRightComparison).app
          (hornUnderlyingBasepoint.obj X) =
      hornUnderlyingBasepointAdjunction.unit.app _ ≫
        hornUnderlyingUnderlyingSpace.map
          ((basepointLeftSquareInverse ≫ₕ basepointLeftSquare).app X) := by
  rw [← basepointRightRoundTripInverse_eq_mate]
  exact unit_mateEquiv hornUnderlyingBasepointAdjunction hornUnderlyingBasepointAdjunction _ X

/-- The actual derived counit at `Y`, compared to the iterated/horn underlying category: its point
is the point of the actual counit followed by the enriched comparison. It is typed out of the
iterated/horn derived free pointed space, so no two enrichments are compared. -/
abbrev comparedCounit (Y : ActualUnderlying.{u, v}) :
    hornUnderlyingBasepoint.obj (underlyingUnderlyingSpace.obj Y) ⟶
      (actualTo Y : HornUnderlying.{u, v}) :=
  hornPointHom _ _ (@ForgetEnrichment.homTo (Ho) (Ho) _ _
      (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) _ _
      (underlyingBasepointAdjunction.counit.app Y) ≫
    hornChoiceMap (derivedBasepoint.obj (underlyingUnderlyingSpace.obj Y)) (actualTo Y))

/-- The iterated/horn derived counit at `Y`, compared back to the actual underlying category
through the inverse comparison. -/
abbrev comparedCounitInverse (Y : HornUnderlying.{u, v}) :
    underlyingBasepoint.obj (hornUnderlyingUnderlyingSpace.obj Y) ⟶
      (hornTo Y : ActualUnderlying.{u, v}) :=
  actualPointHom _ _ (@ForgetEnrichment.homTo (Ho) (Ho) _ _
      (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
      _ _ (hornUnderlyingBasepointAdjunction.counit.app Y) ≫
    hornChoiceInverseMap (derivedBasepoint.obj (hornUnderlyingUnderlyingSpace.obj Y)) (hornTo Y))

/-- The compared counit has the same point as the underlying enriched comparison of the actual
counit. -/
theorem comparedCounit_homTo (Y : ActualUnderlying.{u, v}) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (comparedCounit Y) =
      @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (hornUnderlyingCategoryEquivalence.functor.map
          (underlyingBasepointAdjunction.counit.app Y)) :=
  rfl

/-- The mixed unit/counit composite at an object of the actual underlying category: the
iterated/horn derived unit followed by the iterated/horn derived underlying space of the compared
actual counit. Its type is inferred, so no expected type is propagated into the composite. -/
abbrev mixedUnitCounit (Y : ActualUnderlying.{u, v}) :=
  hornUnderlyingBasepointAdjunction.unit.app (underlyingUnderlyingSpace.obj Y) ≫
    hornUnderlyingUnderlyingSpace.map (comparedCounit Y)

/-- The mixed unit/counit composite at an object of the iterated/horn underlying category: the
actual derived unit followed by the actual derived underlying space of the inverse-compared
iterated/horn counit. -/
abbrev mixedUnitCounitInverse (Y : HornUnderlying.{u, v}) :=
  underlyingBasepointAdjunction.unit.app (hornUnderlyingUnderlyingSpace.obj Y) ≫
    underlyingUnderlyingSpace.map (comparedCounitInverse Y)

/-- The mixed unit/counit triangle at an object of the actual underlying category: the mixed
composite is the identity of the derived underlying space. -/
theorem basepoint_mixed_triangle (Y : ActualUnderlying.{u, v}) :
    @Eq (actualSpace Y ⟶ actualSpace Y) (mixedUnitCounit Y) (𝟙 (actualSpace Y)) := by
  have unitForm := (Adjunction.homEquiv_unit hornUnderlyingBasepointAdjunction
    (underlyingUnderlyingSpace.obj Y) (actualTo Y : HornUnderlying.{u, v}) (comparedCounit Y)).symm
  have square := hornUnderlyingBasepointAdjunction_homEquiv_square
    (underlyingUnderlyingSpace.obj Y) (actualTo Y)
    (underlyingBasepointAdjunction.{u, v}.counit.app Y)
  have triangle := (Adjunction.homEquiv_unit underlyingBasepointAdjunction
    (underlyingUnderlyingSpace.obj Y) Y (underlyingBasepointAdjunction.{u, v}.counit.app Y)).trans
      (underlyingBasepointAdjunction.right_triangle_components Y)
  exact unitForm.trans (square.trans triangle)

/-- The mixed unit/counit triangle at an object of the iterated/horn underlying category. -/
theorem basepoint_mixed_triangle_inverse (Y : HornUnderlying.{u, v}) :
    @Eq (hornSpace Y ⟶ hornSpace Y) (mixedUnitCounitInverse Y) (𝟙 (hornSpace Y)) := by
  have unitForm := (Adjunction.homEquiv_unit underlyingBasepointAdjunction
    (hornUnderlyingUnderlyingSpace.obj Y) (hornTo Y : ActualUnderlying.{u, v})
    (comparedCounitInverse Y)).symm
  have inverse := underlyingBasepointAdjunction_homEquiv_inverse_point
    (hornUnderlyingUnderlyingSpace.obj Y) (hornTo Y)
    (@ForgetEnrichment.homTo (Ho) (Ho) _ _
      (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
      _ _ (hornUnderlyingBasepointAdjunction.{u, v}.counit.app Y))
  have triangle := (Adjunction.homEquiv_unit hornUnderlyingBasepointAdjunction
    (hornUnderlyingUnderlyingSpace.obj Y) Y
    (hornUnderlyingBasepointAdjunction.{u, v}.counit.app Y)).trans
      (hornUnderlyingBasepointAdjunction.right_triangle_components Y)
  exact unitForm.trans (inverse.trans triangle)

end PointedCGWH
