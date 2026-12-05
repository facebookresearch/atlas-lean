/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTripCounit

/-!
# Client: round-trip counits and mixed triangles for the underlying free pointed space adjunctions

The literal triviality of the comparison round trips on maps, the round-trip counit and unit
mate equations with the literal derived counits and units, and the two mixed unit/counit
triangles are exercised at arbitrary objects, including the image of an original pointed map.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointRoundTripCounitClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The comparison round trip fixes the image of an original pointed map in the actual
underlying category. -/
example {Y₀ Y₁ : PointedCGWH.{0, 0}} (f : Y₀ ⟶ Y₁) :
    @Eq (underlyingEquivalence.{0, 0}.functor.obj ((π).obj Y₀) ⟶
        underlyingEquivalence.functor.obj ((π).obj Y₁))
      ((hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        (underlyingEquivalence.functor.map ((π).map f)))
      (underlyingEquivalence.functor.map ((π).map f)) :=
  hornUnderlyingCategoryEquivalence_functor_inverse_map _

/-- The reverse comparison round trip fixes every map of the iterated/horn underlying
category. -/
example {Y₁ Y₂ : HornUnderlying.{0, 0}} (g : Y₁ ⟶ Y₂) :
    @Eq (Y₁ ⟶ Y₂)
      ((hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        g) g :=
  hornUnderlyingCategoryEquivalence_inverse_functor_map g

/-- The round-trip counit mate equations. -/
example (Y : ActualUnderlying.{0, 0}) :
    underlyingBasepoint.map
        ((basepointRightComparison.{0, 0} ≫ᵥ basepointRightComparisonInverse).app Y) ≫
      underlyingBasepointAdjunction.counit.app
        ((hornUnderlyingCategoryEquivalence.functor ⋙
          hornUnderlyingCategoryEquivalence.inverse).obj Y) =
    (basepointLeftSquare ≫ₕ basepointLeftSquareInverse).app (underlyingUnderlyingSpace.obj Y) ≫
      (hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        (underlyingBasepointAdjunction.counit.app Y) :=
  basepointRoundTrip_counit Y

example (Y : HornUnderlying.{0, 0}) :
    hornUnderlyingBasepoint.map
        ((basepointRightComparisonInverse.{0, 0} ≫ᵥ basepointRightComparison).app Y) ≫
      hornUnderlyingBasepointAdjunction.counit.app
        ((hornUnderlyingCategoryEquivalence.inverse ⋙
          hornUnderlyingCategoryEquivalence.functor).obj Y) =
    (basepointLeftSquareInverse ≫ₕ basepointLeftSquare).app
        (hornUnderlyingUnderlyingSpace.obj Y) ≫
      (hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        (hornUnderlyingBasepointAdjunction.counit.app Y) :=
  basepointRoundTripInverse_counit Y

/-- The reverse round-trip unit mate equation. -/
example (X : HoC) :
    (𝟭 HoC ⋙ 𝟭 HoC).map (hornUnderlyingBasepointAdjunction.{0, 0}.unit.app X) ≫
        (basepointRightComparisonInverse ≫ᵥ basepointRightComparison).app
          (hornUnderlyingBasepoint.obj X) =
      hornUnderlyingBasepointAdjunction.unit.app _ ≫
        hornUnderlyingUnderlyingSpace.map
          ((basepointLeftSquareInverse ≫ₕ basepointLeftSquare).app X) :=
  basepointRoundTripInverse_unit X

/-- The mixed triangles; the mixed composite is the horn unit followed by the horn derived
underlying space of the compared actual counit. -/
example (Y : ActualUnderlying.{0, 0}) :
    mixedUnitCounit Y =
      hornUnderlyingBasepointAdjunction.unit.app (underlyingUnderlyingSpace.obj Y) ≫
        hornUnderlyingUnderlyingSpace.map (comparedCounit Y) :=
  rfl

example (Y : ActualUnderlying.{0, 0}) :
    @Eq (actualSpace Y ⟶ actualSpace Y) (mixedUnitCounit Y) (𝟙 (actualSpace Y)) :=
  basepoint_mixed_triangle Y

example (Y : HornUnderlying.{0, 0}) :
    @Eq (hornSpace Y ⟶ hornSpace Y) (mixedUnitCounitInverse Y) (𝟙 (hornSpace Y)) :=
  basepoint_mixed_triangle_inverse Y

/-- The compared counit has the point of the underlying comparison of the actual counit. -/
example (Y : ActualUnderlying.{0, 0}) :
    @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (comparedCounit Y) =
      @ForgetEnrichment.homTo (Ho) (Ho) _ _
        (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
        _ _ (hornUnderlyingCategoryEquivalence.functor.map
          (underlyingBasepointAdjunction.counit.app Y)) :=
  comparedCounit_homTo Y

/-- The mixed triangle at the projection of an original pointed space. -/
example (Y₀ : PointedCGWH.{0, 0}) :
    @Eq (actualSpace ((π).obj Y₀ : ActualUnderlying.{0, 0}) ⟶ actualSpace ((π).obj Y₀))
      (mixedUnitCounit ((π).obj Y₀ : ActualUnderlying.{0, 0}))
      (𝟙 (actualSpace ((π).obj Y₀ : ActualUnderlying.{0, 0}))) :=
  basepoint_mixed_triangle _

end PointedCGWHUnderlyingBasepointRoundTripCounitClient

end
