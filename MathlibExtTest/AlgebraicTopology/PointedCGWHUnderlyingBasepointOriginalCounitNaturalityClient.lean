/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalCounitNaturality

/-!
# Client: naturality of the original counit readback

For an original pointed CGWH map `g`, the original counit word is natural, and the derived, actual
underlying and iterated/horn underlying Hom bijections send the word followed by `π g` to the
projected underlying map followed by the right comparison, keeping both comparisons.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointOriginalCounitNaturalityClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable {Y₀ Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁)

/-- The word, spelled with the left comparison and the original counit, is natural. -/
example :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
        ((DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
            ((Under.forget CGWH.point).obj Y₁) ≫
          (π).map ((Under.costarAdjForget CGWH.point).counit.app Y₁)) =
      ((DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
            ((Under.forget CGWH.point).obj Y₀) ≫
          (π).map ((Under.costarAdjForget CGWH.point).counit.app Y₀)) ≫ (π).map g :=
  originalCounitWord_naturality g

/-- Both forms of the derived readback of the word followed by `π g`. -/
example :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      originalRightComparison Y₀ ≫ derivedUnderlyingSpace.map ((π).map g) :=
  derivedBasepointAdjunction_homEquiv_counit_original_comp g

example :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₀ ≫
        derivedUnderlyingSpace.map ((π).map g) :=
  derivedBasepointAdjunction_homEquiv_counit_original_comp g

example :
    derivedBasepointAdjunction.homEquiv _ _
        (derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
          originalCounitWord Y₁) =
      (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ :=
  derivedBasepointAdjunction_homEquiv_counit_original_source g

/-- The actual and iterated/horn underlying readbacks on the nonidentity map. -/
example :
    underlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₁)
        (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g))) =
      (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ :=
  underlyingBasepointAdjunction_counit_original_naturality g

example :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₁))
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₁)
        (hornPointHom _ ((π).obj Y₁)
          (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) ≫
            hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
              ((π).obj Y₁))))
      ((πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁) :=
  hornUnderlyingBasepointAdjunction_counit_original_naturality g

end PointedCGWHUnderlyingBasepointOriginalCounitNaturalityClient

end
