/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTripCounitNaturality

/-!
# Client: the round-trip counits on the original counit word along a pointed map

For an original pointed CGWH map `g`, the actual and iterated/horn underlying counits read the
original counit word followed by `π g` through the projected underlying map and the right
comparison, and the two round-trip counits return that point (respectively the compared point).
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointRoundTripCounitNaturalityClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable {Y₀ Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁)

/-- The data: both original comparisons and the original counit word. -/
example :
    originalNaturalityRight g =
      (πC).map ((Under.forget CGWH.point).map g) ≫
        (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₁ :=
  rfl

example :
    originalNaturalityPoint g =
      actualPointHom _ _ (ordinaryPointEquiv _ _
        (((DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
            ((Under.forget CGWH.point).obj Y₀) ≫
          (π).map ((Under.costarAdjForget CGWH.point).counit.app Y₀)) ≫ (π).map g)) :=
  rfl

/-- The actual and iterated/horn counits on the nonidentity map. -/
example :
    underlyingBasepoint.map (originalNaturalityRight g) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      originalNaturalityPoint g :=
  underlyingBasepointAdjunction_counit_original_naturality_word g

example :
    hornUnderlyingBasepoint.map (originalNaturalityRight g) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      hornOriginalNaturalityPoint g :=
  hornUnderlyingBasepointAdjunction_counit_original_naturality_word g

/-- The two round-trip counits along `g`, and the literal round trips of the points. -/
example :
    underlyingBasepoint.map (originalNaturalityRight g ≫
          (basepointRightComparison.{0, 0} ≫ᵥ basepointRightComparisonInverse).app
            ((π).obj Y₁)) ≫
        underlyingBasepointAdjunction.counit.app
          ((hornUnderlyingCategoryEquivalence.functor ⋙
            hornUnderlyingCategoryEquivalence.inverse).obj ((π).obj Y₁)) =
      (hornUnderlyingCategoryEquivalence.functor ⋙ hornUnderlyingCategoryEquivalence.inverse).map
        (originalNaturalityPoint g) :=
  basepointRoundTrip_counit_original_naturality g

example :
    hornUnderlyingBasepoint.map (originalNaturalityRight g ≫
          (basepointRightComparisonInverse.{0, 0} ≫ᵥ basepointRightComparison).app
            ((π).obj Y₁)) ≫
        hornUnderlyingBasepointAdjunction.counit.app
          ((hornUnderlyingCategoryEquivalence.inverse ⋙
            hornUnderlyingCategoryEquivalence.functor).obj ((π).obj Y₁)) =
      (hornUnderlyingCategoryEquivalence.inverse ⋙ hornUnderlyingCategoryEquivalence.functor).map
        (hornOriginalNaturalityPoint g) :=
  basepointRoundTripInverse_counit_original_naturality g

example :
    @Eq (underlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
        ((π).obj Y₁ : ActualUnderlying.{0, 0}))
      ((hornUnderlyingCategoryEquivalence.functor ⋙
        hornUnderlyingCategoryEquivalence.inverse).map (originalNaturalityPoint g))
      (originalNaturalityPoint g) :=
  originalNaturalityPoint_roundTrip g

example :
    @Eq (hornUnderlyingBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶
        ((π).obj Y₁ : HornUnderlying.{0, 0}))
      ((hornUnderlyingCategoryEquivalence.inverse ⋙
        hornUnderlyingCategoryEquivalence.functor).map (hornOriginalNaturalityPoint g))
      (hornOriginalNaturalityPoint g) :=
  hornOriginalNaturalityPoint_roundTrip g

end PointedCGWHUnderlyingBasepointRoundTripCounitNaturalityClient

end
