/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointMate

/-!
# Reverse mate squares and round trips for the underlying free pointed space adjunctions

The mate square relating the actual and iterated/horn underlying free pointed space adjunctions
through the underlying enriched comparison is transported in the reverse direction, through the
exact inverse comparison: the reverse left square has identity components, it is built from the
earned left square and the unit of the underlying comparison equivalence, and its mate under the
two adjunctions is the explicit reverse right comparison, whose components are identities and
whose naturality is the agreement of the two inverse equivalences on maps through the inverse
comparison. The reverse unit and counit mate equations hold literally.

Composing the forward and reverse squares in either order gives round trips with identity
components; by the functoriality of mates (`mateEquiv_vcomp`) the right round trips are the mates
of the left round trips. No enriched adjunction is asserted and no two enrichments are compared.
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

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- An object of the iterated/horn underlying category as an object of the pointed homotopy
category. This is the object itself; no enrichment occurs in the term. -/
abbrev hornTo (Y : HornUnderlying.{u, v}) : Ho := Y

/-- The derived underlying space of an object of the actual underlying category. -/
abbrev actualSpace (Y : ActualUnderlying.{u, v}) : HoC := derivedUnderlyingSpace.obj (actualTo Y)

/-- The derived underlying space of an object of the iterated/horn underlying category. -/
abbrev hornSpace (Y : HornUnderlying.{u, v}) : HoC := derivedUnderlyingSpace.obj (hornTo Y)

/-- The inverse of the actual equivalence on the inverse comparison of a map, with its objects
given explicitly. -/
abbrev actualInverseComparisonMap {Y₁ Y₂ : HornUnderlying.{u, v}} (g : Y₁ ⟶ Y₂) :=
  underlyingEquivalence.inverse.map (X := hornUnderlyingCategoryEquivalence.inverse.obj Y₁)
    (Y := hornUnderlyingCategoryEquivalence.inverse.obj Y₂)
    (hornUnderlyingCategoryEquivalence.inverse.map g)

/-- The inverse comparison of the iterated/horn image of a localized map is its actual image. -/
theorem hornUnderlyingCategoryEquivalence_inverse_map_basepoint {X₁ X₂ : HoC} (f : X₁ ⟶ X₂) :
    @Eq (underlyingBasepoint.{u, v}.obj X₁ ⟶ underlyingBasepoint.obj X₂)
      (hornUnderlyingCategoryEquivalence.inverse.map (hornUnderlyingBasepoint.map f))
      (underlyingBasepoint.map f) := by
  have point : @Eq (𝟙_ (Ho) ⟶ (derivedSelfHom.{u, v}.obj
      (op (derivedBasepoint.obj X₁))).obj (derivedBasepoint.obj X₂))
      (ordinaryPoint iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility
          (derivedBasepoint.map f) ≫
        hornChoiceInverseMap (derivedBasepoint.obj X₁) (derivedBasepoint.obj X₂))
      (ordinaryPoint cofibrantReplacement fibrantReplacement selfHomClassCompatibility
        (derivedBasepoint.map f)) :=
    (congrArg (· ≫ hornChoiceInverseMap (derivedBasepoint.obj X₁) (derivedBasepoint.obj X₂))
      (hornOrdinaryPointEquiv_apply (derivedBasepoint.map f)).symm).trans
        (hornOrdinaryPointEquiv_comp_inverse (derivedBasepoint.map f))
  exact congrArg (@ForgetEnrichment.homOf (Ho) (Ho) _ _
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
    (derivedBasepoint.obj X₁) (derivedBasepoint.obj X₂)) point

/-- The reverse left square: the actual left adjoint is the iterated/horn left adjoint followed
by the inverse comparison, with identity components. -/
def basepointLeftSquareInverse :
    TwoSquare (𝟭 HoC) hornUnderlyingBasepoint.{u, v} underlyingBasepoint
      hornUnderlyingCategoryEquivalence.inverse where
  app X := 𝟙 (underlyingBasepoint.obj X)
  naturality X₁ X₂ f := by
    have e1 : @Eq (underlyingBasepoint.{u, v}.obj X₁ ⟶ underlyingBasepoint.obj X₂)
        (underlyingBasepoint.map f ≫ 𝟙 (underlyingBasepoint.obj X₂))
        (underlyingBasepoint.map f) := Category.comp_id _
    have e2 : @Eq (underlyingBasepoint.{u, v}.obj X₁ ⟶ underlyingBasepoint.obj X₂)
        (𝟙 (underlyingBasepoint.obj X₁) ≫
          hornUnderlyingCategoryEquivalence.inverse.map (hornUnderlyingBasepoint.map f))
        (hornUnderlyingCategoryEquivalence.inverse.map (hornUnderlyingBasepoint.map f)) :=
      Category.id_comp _
    exact e1.trans ((hornUnderlyingCategoryEquivalence_inverse_map_basepoint f).symm.trans
      e2.symm)

/-- The reverse left square has identity components. -/
theorem basepointLeftSquareInverse_app (X : HoC) :
    basepointLeftSquareInverse.{u, v}.app X = 𝟙 (underlyingBasepoint.obj X) :=
  rfl

/-- The two inverse equivalences agree on maps through the inverse comparison. -/
theorem underlyingEquivalence_inverse_map_inverse {Y₁ Y₂ : HornUnderlying.{u, v}}
    (g : Y₁ ⟶ Y₂) :
    @Eq (hornTo Y₁ ⟶ hornTo Y₂) (actualInverseComparisonMap g)
      (hornUnderlyingEquivalence.inverse.map g) := by
  let p := @ForgetEnrichment.homTo (Ho) (Ho) _ _
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    Y₁ Y₂ g
  have actual : @Eq (hornTo Y₁ ⟶ hornTo Y₂) (actualInverseComparisonMap g)
      ((ordinaryPointEquiv (hornTo Y₁) (hornTo Y₂)).symm
        (p ≫ hornChoiceInverseMap (hornTo Y₁) (hornTo Y₂))) :=
    underlyingEquivalence_inverse_map (hornUnderlyingCategoryEquivalence.inverse.map g)
  have choice : @Eq (hornTo Y₁ ⟶ hornTo Y₂)
      ((ordinaryPointEquiv (hornTo Y₁) (hornTo Y₂)).symm
        (p ≫ hornChoiceInverseMap (hornTo Y₁) (hornTo Y₂)))
      ((pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
        hornOrdinaryPoint_bijective (hornTo Y₁) (hornTo Y₂)).symm p) :=
    ordinaryPointEquiv_symm_comp_inverse (hornTo Y₁) (hornTo Y₂) p
  have horn : @Eq (hornTo Y₁ ⟶ hornTo Y₂) (hornUnderlyingEquivalence.inverse.map g)
      ((pointEquivOfBijective iteratedCofibrantReplacement hornFibrantReplacement
        hornOrdinaryPoint_bijective (hornTo Y₁) (hornTo Y₂)).symm p) :=
    hornUnderlyingEquivalence_inverse_map' g
  exact (actual.trans choice).trans horn.symm

/-- The reverse right comparison, with identity components. -/
def basepointRightComparisonInverse :
    TwoSquare hornUnderlyingUnderlyingSpace.{u, v} hornUnderlyingCategoryEquivalence.inverse
      (𝟭 HoC) underlyingUnderlyingSpace where
  app Y := 𝟙 (derivedUnderlyingSpace.obj (hornTo Y))
  naturality Y₁ Y₂ g := by
    have e1 : @Eq (derivedUnderlyingSpace.obj (hornTo Y₁) ⟶
        derivedUnderlyingSpace.obj (hornTo Y₂))
        (derivedUnderlyingSpace.map (hornUnderlyingEquivalence.inverse.map g) ≫
          𝟙 (derivedUnderlyingSpace.obj (hornTo Y₂)))
        (derivedUnderlyingSpace.map (hornUnderlyingEquivalence.inverse.map g)) :=
      Category.comp_id _
    have e2 : @Eq (derivedUnderlyingSpace.obj (hornTo Y₁) ⟶
        derivedUnderlyingSpace.obj (hornTo Y₂))
        (𝟙 (derivedUnderlyingSpace.obj (hornTo Y₁)) ≫
          derivedUnderlyingSpace.map (actualInverseComparisonMap g))
        (derivedUnderlyingSpace.map (actualInverseComparisonMap g)) :=
      Category.id_comp _
    have e3 : @Eq (derivedUnderlyingSpace.obj (hornTo Y₁) ⟶
        derivedUnderlyingSpace.obj (hornTo Y₂))
        (derivedUnderlyingSpace.map (actualInverseComparisonMap g))
        (derivedUnderlyingSpace.map (hornUnderlyingEquivalence.inverse.map g)) :=
      congrArg derivedUnderlyingSpace.map (underlyingEquivalence_inverse_map_inverse g)
    exact e1.trans (e3.symm.trans e2.symm)

/-- The reverse right comparison is the mate of the reverse left square under the two
underlying free pointed space adjunctions. -/
theorem basepointRightComparisonInverse_eq_mate :
    mateEquiv hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
        basepointLeftSquareInverse.{u, v} = basepointRightComparisonInverse := by
  apply NatTrans.ext
  funext Y
  have counit := mateEquiv_counit hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
    basepointLeftSquareInverse.{u, v} Y
  rw [basepointLeftSquareInverse_app] at counit
  have counit' := counit.trans (Category.id_comp _)
  have mate : (mateEquiv hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
      basepointLeftSquareInverse.{u, v}).app Y =
        underlyingBasepointAdjunction.homEquiv _ _
          (hornUnderlyingCategoryEquivalence.inverse.map
            (hornUnderlyingBasepointAdjunction.counit.app Y)) :=
    ((underlyingBasepointAdjunction.homEquiv _ _).apply_symm_apply _).symm.trans
      (congrArg (underlyingBasepointAdjunction.homEquiv _ _)
        ((underlyingBasepointAdjunction.homEquiv_counit _ _ _).trans counit'))
  rw [mate]
  change @Eq (derivedUnderlyingSpace.obj (hornUnderlyingEquivalence.inverse.obj Y) ⟶
      derivedUnderlyingSpace.obj (hornTo Y)) _
    (𝟙 (derivedUnderlyingSpace.obj (hornTo Y)))
  have inverse := underlyingBasepointAdjunction_homEquiv_inverse_point
    (hornUnderlyingUnderlyingSpace.obj Y) (hornTo Y)
    (@ForgetEnrichment.homTo (Ho) (Ho) _ _
      (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
      _ _ (hornUnderlyingBasepointAdjunction.{u, v}.counit.app Y))
  have triangle : @Eq (hornUnderlyingUnderlyingSpace.{u, v}.obj Y ⟶
      hornUnderlyingUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv _ _
        (hornUnderlyingBasepointAdjunction.counit.app Y)) (𝟙 _) :=
    (Adjunction.homEquiv_unit _ _ _ _).trans
      (hornUnderlyingBasepointAdjunction.right_triangle_components Y)
  exact inverse.trans triangle

/-- The reverse right comparison has identity components. -/
theorem basepointRightComparisonInverse_app (Y : HornUnderlying.{u, v}) :
    basepointRightComparisonInverse.{u, v}.app Y = 𝟙 (derivedUnderlyingSpace.obj (hornTo Y)) :=
  rfl

/-- The right comparison has identity components. -/
theorem basepointRightComparison_app (Y : ActualUnderlying.{u, v}) :
    basepointRightComparison.{u, v}.app Y = 𝟙 (derivedUnderlyingSpace.obj (actualTo Y)) :=
  rfl

/-- The reverse unit mate equation. -/
theorem basepointRightComparisonInverse_unit (X : HoC) :
    (𝟭 HoC).map (hornUnderlyingBasepointAdjunction.{u, v}.unit.app X) ≫
        basepointRightComparisonInverse.app (hornUnderlyingBasepoint.obj X) =
      underlyingBasepointAdjunction.unit.app X ≫
        underlyingUnderlyingSpace.map (basepointLeftSquareInverse.app X) := by
  rw [← basepointRightComparisonInverse_eq_mate]
  exact unit_mateEquiv hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
    basepointLeftSquareInverse X

/-- The reverse counit mate equation. -/
theorem basepointRightComparisonInverse_counit (Y : HornUnderlying.{u, v}) :
    underlyingBasepoint.map (basepointRightComparisonInverse.app Y) ≫
        underlyingBasepointAdjunction.counit.app
          (hornUnderlyingCategoryEquivalence.inverse.obj Y) =
      basepointLeftSquareInverse.app (hornUnderlyingUnderlyingSpace.obj Y) ≫
        hornUnderlyingCategoryEquivalence.inverse.map
          (hornUnderlyingBasepointAdjunction.counit.app Y) := by
  rw [← basepointRightComparisonInverse_eq_mate]
  exact mateEquiv_counit hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
    basepointLeftSquareInverse Y

/-- The left round trip from the actual adjunction has identity components. -/
theorem basepointLeftRoundTrip_app (X : HoC) :
    (basepointLeftSquare.{u, v} ≫ₕ basepointLeftSquareInverse).app X = 𝟙 _ := by
  rw [hComp_app, basepointLeftSquare_app, basepointLeftSquareInverse_app]
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

/-- The left round trip from the iterated/horn adjunction has identity components. -/
theorem basepointLeftRoundTripInverse_app (X : HoC) :
    (basepointLeftSquareInverse.{u, v} ≫ₕ basepointLeftSquare).app X = 𝟙 _ := by
  rw [hComp_app, basepointLeftSquare_app, basepointLeftSquareInverse_app]
  exact (Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)

/-- Functoriality of mates: the right round trip from the actual adjunction is the mate of the
left round trip. -/
theorem basepointRightRoundTrip_eq_mate :
    mateEquiv underlyingBasepointAdjunction underlyingBasepointAdjunction
        (basepointLeftSquare.{u, v} ≫ₕ basepointLeftSquareInverse) =
      basepointRightComparison ≫ᵥ basepointRightComparisonInverse := by
  rw [mateEquiv_vcomp underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
    underlyingBasepointAdjunction, basepointRightComparison_eq_mate,
    basepointRightComparisonInverse_eq_mate]

/-- Functoriality of mates: the right round trip from the iterated/horn adjunction is the mate
of the left round trip. -/
theorem basepointRightRoundTripInverse_eq_mate :
    mateEquiv hornUnderlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
        (basepointLeftSquareInverse.{u, v} ≫ₕ basepointLeftSquare) =
      basepointRightComparisonInverse ≫ᵥ basepointRightComparison := by
  rw [mateEquiv_vcomp hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
    hornUnderlyingBasepointAdjunction, basepointRightComparison_eq_mate,
    basepointRightComparisonInverse_eq_mate]

/-- The right round trip from the actual adjunction has identity components. -/
theorem basepointRightRoundTrip_app (Y : ActualUnderlying.{u, v}) :
    @Eq (actualSpace Y ⟶ actualSpace Y)
      ((basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app Y)
      (𝟙 (actualSpace Y)) := by
  have unfold : @Eq (actualSpace Y ⟶ actualSpace Y)
      ((basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app Y)
      (𝟙 (actualSpace Y) ≫ 𝟙 (actualSpace Y) ≫ 𝟙 (actualSpace Y) ≫
        𝟙 (actualSpace Y) ≫ 𝟙 (actualSpace Y)) := rfl
  refine unfold.trans ?_
  simp only [Category.id_comp]

/-- The right round trip from the iterated/horn adjunction has identity components. -/
theorem basepointRightRoundTripInverse_app (Y : HornUnderlying.{u, v}) :
    @Eq (hornSpace Y ⟶ hornSpace Y)
      ((basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app Y)
      (𝟙 (hornSpace Y)) := by
  have unfold : @Eq (hornSpace Y ⟶ hornSpace Y)
      ((basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app Y)
      (𝟙 (hornSpace Y) ≫ 𝟙 (hornSpace Y) ≫ 𝟙 (hornSpace Y) ≫
        𝟙 (hornSpace Y) ≫ 𝟙 (hornSpace Y)) := rfl
  refine unfold.trans ?_
  simp only [Category.id_comp]

/-- The unit mate equation of the round trip from the actual adjunction. -/
theorem basepointRoundTrip_unit (X : HoC) :
    (𝟭 HoC ⋙ 𝟭 HoC).map (underlyingBasepointAdjunction.{u, v}.unit.app X) ≫
        (basepointRightComparison ≫ᵥ basepointRightComparisonInverse).app
          (underlyingBasepoint.obj X) =
      underlyingBasepointAdjunction.unit.app _ ≫
        underlyingUnderlyingSpace.map
          ((basepointLeftSquare ≫ₕ basepointLeftSquareInverse).app X) := by
  rw [← basepointRightRoundTrip_eq_mate]
  exact unit_mateEquiv underlyingBasepointAdjunction underlyingBasepointAdjunction _ X

end PointedCGWH
