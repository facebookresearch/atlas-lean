/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointCounitLocalizedInverse
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTripCounitNaturality

/-!
# The localized right inverse against the round-trip source maps of an original pointed map

For the original `Under.costar ⊣ Under.forget` adjunction and an original pointed map
`g : Y₀ ⟶ Y₁`, the source map `h g` of the round-trip counit comparison is the projected
underlying map of `g` followed by the right comparison at `Y₁`. The actual round-trip source map
is `h g` followed by the actual right round trip at `π Y₁`, and the iterated/horn one is `h g`
followed by the iterated/horn right round trip (independent replacement records).

Through the literal localized inverse of the right comparison:

* the inverse at `Y₀` followed by `h g` is the derived underlying space of `π g`, and `h g`
  followed by the inverse at `Y₁` is the projected underlying map of `g`;
* the same two equations hold for the actual and the iterated/horn round-trip source maps, read
  in the derived underlying spaces of the respective objects.

Both original comparison words are kept; no enriched invariance is asserted.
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

/-- The localized inverse at `Y₀` followed by `h g` is the derived underlying space of `π g`. -/
theorem inv_originalNaturalityRight {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    inv (originalRightComparison Y₀) ≫ originalNaturalityRight g =
      derivedUnderlyingSpace.map ((π).map g) :=
  (congrArg (inv (originalRightComparison Y₀) ≫ ·) (originalRightComparison_naturality g)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ derivedUnderlyingSpace.map ((π).map g)) (IsIso.inv_hom_id _)).trans
        (Category.id_comp _)))

/-- `h g` followed by the localized inverse at `Y₁` is the projected underlying map of `g`. -/
theorem originalNaturalityRight_inv {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    originalNaturalityRight g ≫ inv (originalRightComparison Y₁) =
      (πC).map ((Under.forget CGWH.point).map g) :=
  (Category.assoc _ _ _).trans
    ((congrArg ((πC).map ((Under.forget CGWH.point).map g) ≫ ·) (IsIso.hom_inv_id _)).trans
      (Category.comp_id _))

/-- The actual round-trip source map: `h g` followed by the actual right round trip at `π Y₁`.
Its type is inferred. -/
abbrev roundTripSource {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :=
  originalNaturalityRight g ≫
    (basepointRightComparison.{u, v} ≫ᵥ basepointRightComparisonInverse).app ((π).obj Y₁)

/-- The iterated/horn round-trip source map: `h g` followed by the iterated/horn right round trip
at `π Y₁`. Its type is inferred. -/
abbrev hornRoundTripSource {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :=
  originalNaturalityRight g ≫
    (basepointRightComparisonInverse.{u, v} ≫ᵥ basepointRightComparison).app
      ((π).obj Y₁ : HornUnderlying.{u, v})

/-- The actual round-trip source map is `h g`, read in the derived underlying space of `π Y₁`. -/
theorem roundTripSource_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶
        actualSpace ((π).obj Y₁ : ActualUnderlying.{u, v}))
      (roundTripSource g) (originalNaturalityRight g) :=
  (congrArg (originalNaturalityRight g ≫ ·) (basepointRightRoundTrip_app ((π).obj Y₁))).trans
    (Category.comp_id _)

/-- The iterated/horn round-trip source map is `h g`, read in the derived underlying space of
`π Y₁`. -/
theorem hornRoundTripSource_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶
        hornSpace ((π).obj Y₁ : HornUnderlying.{u, v}))
      (hornRoundTripSource g) (originalNaturalityRight g) :=
  (congrArg (originalNaturalityRight g ≫ ·)
    (basepointRightRoundTripInverse_app ((π).obj Y₁))).trans (Category.comp_id _)

/-- The localized inverse at `Y₀` followed by the actual round-trip source map. -/
abbrev invRoundTripSource {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :=
  inv (originalRightComparison Y₀) ≫ roundTripSource g

/-- The localized inverse at `Y₀` followed by the iterated/horn round-trip source map. -/
abbrev invHornRoundTripSource {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :=
  inv (originalRightComparison Y₀) ≫ hornRoundTripSource g

/-- The actual round-trip source map followed by the localized inverse at `Y₁`, composed through
the derived underlying space of `π Y₁`. -/
abbrev roundTripSourceInv {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    (πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ (πC).obj ((Under.forget CGWH.point).obj Y₁) :=
  @CategoryStruct.comp HoC _ _ (actualSpace ((π).obj Y₁ : ActualUnderlying.{u, v})) _
    (roundTripSource g) (inv (originalRightComparison Y₁))

/-- The iterated/horn round-trip source map followed by the localized inverse at `Y₁`, composed
through the derived underlying space of `π Y₁`. -/
abbrev hornRoundTripSourceInv {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    (πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ (πC).obj ((Under.forget CGWH.point).obj Y₁) :=
  @CategoryStruct.comp HoC _ _ (hornSpace ((π).obj Y₁ : HornUnderlying.{u, v})) _
    (hornRoundTripSource g) (inv (originalRightComparison Y₁))

/-- The localized inverse at `Y₀` followed by the actual round-trip source map is the derived
underlying space of `π g`. -/
theorem invRoundTripSource_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq (derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
        actualSpace ((π).obj Y₁ : ActualUnderlying.{u, v}))
      (invRoundTripSource g) (derivedUnderlyingSpace.map ((π).map g)) :=
  (congrArg (inv (originalRightComparison Y₀) ≫ ·) (roundTripSource_eq g)).trans
    (inv_originalNaturalityRight g)

/-- The localized inverse at `Y₀` followed by the iterated/horn round-trip source map is the
derived underlying space of `π g`. -/
theorem invHornRoundTripSource_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq (derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
        hornSpace ((π).obj Y₁ : HornUnderlying.{u, v}))
      (invHornRoundTripSource g) (derivedUnderlyingSpace.map ((π).map g)) :=
  (congrArg (inv (originalRightComparison Y₀) ≫ ·) (hornRoundTripSource_eq g)).trans
    (inv_originalNaturalityRight g)

/-- The actual round-trip source map followed by the localized inverse at `Y₁` is the projected
underlying map of `g`. -/
theorem roundTripSourceInv_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    roundTripSourceInv g = (πC).map ((Under.forget CGWH.point).map g) :=
  (congrArg (· ≫ inv (originalRightComparison Y₁)) (roundTripSource_eq g)).trans
    (originalNaturalityRight_inv g)

/-- The iterated/horn round-trip source map followed by the localized inverse at `Y₁` is the
projected underlying map of `g`. -/
theorem hornRoundTripSourceInv_eq {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    hornRoundTripSourceInv g = (πC).map ((Under.forget CGWH.point).map g) :=
  (congrArg (· ≫ inv (originalRightComparison Y₁)) (hornRoundTripSource_eq g)).trans
    (originalNaturalityRight_inv g)

end PointedCGWH
