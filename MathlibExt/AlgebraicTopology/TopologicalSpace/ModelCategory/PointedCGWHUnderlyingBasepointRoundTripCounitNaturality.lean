/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalCounitNaturality
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTripCounit

/-!
# The round-trip counits on the original counit word along a nonidentity pointed map

For the original `Under.costar ⊣ Under.forget` adjunction and an original pointed map
`g : Y₀ ⟶ Y₁`, write `h g` for the projected underlying map followed by the right comparison at
`Y₁`, and `p g` for the point of the original counit word at `Y₀` followed by `π g`.

* On the actual underlying category, the free pointed space of `h g` followed by the actual
  counit at `π Y₁` is `p g`; on the iterated/horn underlying category (independent replacement
  records), the same holds for the compared point.
* The actual round-trip counit at `π Y₁`, precomposed with `h g`, gives the round trip of `p g`,
  which is `p g` itself; dually for the iterated/horn round-trip counit and the compared point.

Both original comparison maps are kept. No enrichment structures or replacement records are
compared, and no enriched invariance is asserted.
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
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The projected underlying map of `g` followed by the right comparison at `Y₁`. -/
abbrev originalNaturalityRight {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    (πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₁) :=
  (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁

/-- The point of the original counit word at `Y₀` followed by `π g`, as a morphism of the actual
underlying category. -/
abbrev originalNaturalityPoint {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    underlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
      ((π).obj Y₁ : ActualUnderlying.{u, v}) :=
  actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g))

/-- The compared point of the original counit word at `Y₀` followed by `π g`, as a morphism of
the iterated/horn underlying category. -/
abbrev hornOriginalNaturalityPoint {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    hornUnderlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
      ((π).obj Y₁ : HornUnderlying.{u, v}) :=
  hornPointHom _ ((π).obj Y₁) (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) ≫
    hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
      ((π).obj Y₁))

/-- The actual underlying counit on the nonidentity map: the actual free pointed space of `h g`
followed by the actual counit at `π Y₁` is `p g`. -/
theorem underlyingBasepointAdjunction_counit_original_naturality_word
    {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    underlyingBasepoint.map (originalNaturalityRight g) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      originalNaturalityPoint g :=
  (underlyingBasepointAdjunction.homEquiv_counit _ _ _).symm.trans
    ((Equiv.symm_apply_eq _).2 (underlyingBasepointAdjunction_counit_original_naturality g).symm)

/-- The iterated/horn underlying counit on the nonidentity map, through the exact comparison. -/
theorem hornUnderlyingBasepointAdjunction_counit_original_naturality_word
    {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    hornUnderlyingBasepoint.map (originalNaturalityRight g) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      hornOriginalNaturalityPoint g :=
  (hornUnderlyingBasepointAdjunction.homEquiv_counit _ _ _).symm.trans
    ((Equiv.symm_apply_eq _).2
      (hornUnderlyingBasepointAdjunction_counit_original_naturality g).symm)

/-- The actual round-trip counit on the original counit word along `g`: precomposed with `h g`,
it gives the round trip of `p g`. -/
theorem basepointRoundTrip_counit_original_naturality {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    underlyingBasepoint.map (originalNaturalityRight g ≫
          (basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app
            ((π).obj Y₁)) ≫
        underlyingBasepointAdjunction.counit.app
          ((hornUnderlyingCategoryEquivalence.functor ⋙
            hornUnderlyingCategoryEquivalence.inverse).obj ((π).obj Y₁)) =
      (hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        (originalNaturalityPoint g) := by
  have split := underlyingBasepoint.map_comp (originalNaturalityRight g)
    ((basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app ((π).obj Y₁))
  have roundTrip := (basepointRoundTrip_counit ((π).obj Y₁)).trans
    ((congrArg (· ≫ (hornUnderlyingCategoryEquivalence.functor ⋙
      hornUnderlyingCategoryEquivalence.inverse).map
      (underlyingBasepointAdjunction.counit.app ((π).obj Y₁)))
        (basepointLeftRoundTrip_app (underlyingUnderlyingSpace.obj ((π).obj Y₁)))).trans
          (Category.id_comp _))
  have commute := (congrArg (· ≫ (hornUnderlyingCategoryEquivalence.functor ⋙
      hornUnderlyingCategoryEquivalence.inverse).map
      (underlyingBasepointAdjunction.counit.app ((π).obj Y₁)))
      (hornUnderlyingCategoryEquivalence_functor_inverse_map
        (underlyingBasepoint.map (originalNaturalityRight g))).symm).trans
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg (hornUnderlyingCategoryEquivalence.functor ⋙
        hornUnderlyingCategoryEquivalence.inverse).map
          (underlyingBasepointAdjunction_counit_original_naturality_word g)))
  exact (congrArg (· ≫ underlyingBasepointAdjunction.counit.app _) split).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (underlyingBasepoint.map (originalNaturalityRight g) ≫ ·) roundTrip).trans commute))

/-- The round trip of `p g` is `p g`. -/
theorem originalNaturalityPoint_roundTrip {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq (underlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
        ((π).obj Y₁ : ActualUnderlying.{u, v}))
      ((hornUnderlyingCategoryEquivalence.functor ⋙
        hornUnderlyingCategoryEquivalence.inverse).map (originalNaturalityPoint g))
      (originalNaturalityPoint g) :=
  hornUnderlyingCategoryEquivalence_functor_inverse_map _

/-- The iterated/horn round-trip counit on the original counit word along `g`: precomposed with
`h g`, it gives the reverse round trip of the compared point. -/
theorem basepointRoundTripInverse_counit_original_naturality {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    hornUnderlyingBasepoint.map (originalNaturalityRight g ≫
          (basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app
            ((π).obj Y₁)) ≫
        hornUnderlyingBasepointAdjunction.counit.app
          ((hornUnderlyingCategoryEquivalence.inverse ⋙
            hornUnderlyingCategoryEquivalence.functor).obj ((π).obj Y₁)) =
      (hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        (hornOriginalNaturalityPoint g) := by
  have split := hornUnderlyingBasepoint.map_comp (originalNaturalityRight g)
    ((basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app
      ((π).obj Y₁))
  have roundTrip := (basepointRoundTripInverse_counit ((π).obj Y₁)).trans
    ((congrArg (· ≫ (hornUnderlyingCategoryEquivalence.inverse ⋙
      hornUnderlyingCategoryEquivalence.functor).map
      (hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁)))
        (basepointLeftRoundTripInverse_app (hornUnderlyingUnderlyingSpace.obj ((π).obj Y₁)))).trans
          (Category.id_comp _))
  have commute := (congrArg (· ≫ (hornUnderlyingCategoryEquivalence.inverse ⋙
      hornUnderlyingCategoryEquivalence.functor).map
      (hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁)))
      (hornUnderlyingCategoryEquivalence_inverse_functor_map
        (hornUnderlyingBasepoint.map (originalNaturalityRight g))).symm).trans
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg (hornUnderlyingCategoryEquivalence.inverse ⋙
        hornUnderlyingCategoryEquivalence.functor).map
          (hornUnderlyingBasepointAdjunction_counit_original_naturality_word g)))
  exact (congrArg (· ≫ hornUnderlyingBasepointAdjunction.counit.app _) split).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (hornUnderlyingBasepoint.map (originalNaturalityRight g) ≫ ·) roundTrip).trans
      commute))

/-- The reverse round trip of the compared point is the compared point. -/
theorem hornOriginalNaturalityPoint_roundTrip {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq (hornUnderlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
        ((π).obj Y₁ : HornUnderlying.{u, v}))
      ((hornUnderlyingCategoryEquivalence.inverse ⋙
        hornUnderlyingCategoryEquivalence.functor).map (hornOriginalNaturalityPoint g))
      (hornOriginalNaturalityPoint g) :=
  hornUnderlyingCategoryEquivalence_inverse_functor_map _

end PointedCGWH
