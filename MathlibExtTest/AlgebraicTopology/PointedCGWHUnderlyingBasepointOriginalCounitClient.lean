/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalCounit

/-!
# Client: the original counit read on the underlying pointed categories

At an original pointed CGWH space, the original `Under.costar ⊣ Under.forget` counit word, read
through the left comparison, corresponds to the right comparison under the derived, actual
underlying and iterated/horn underlying Hom bijections, and both underlying counit equations hold.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointOriginalCounitClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The original counit word is the left comparison followed by the projected original
`Under.costar ⊣ Under.forget` counit. -/
example (Y₀ : PointedCGWH.{0, 0}) :
    originalCounitWord Y₀ =
      (DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
          ((Under.forget CGWH.point).obj Y₀) ≫
        (π).map ((Under.costarAdjForget CGWH.point).counit.app Y₀) :=
  rfl

/-- The derived counit factorization as a Hom-bijection statement. -/
example (Y₀ : PointedCGWH.{0, 0}) :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀) =
      (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₀ :=
  derivedBasepointAdjunction_homEquiv_counit_original Y₀

/-- The actual underlying readback and counit equation. -/
example (Y₀ : PointedCGWH.{0, 0}) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₀)
        (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀))) =
      originalRightComparison Y₀ :=
  underlyingBasepointAdjunction_counit_original Y₀

example (Y₀ : PointedCGWH.{0, 0}) :
    underlyingBasepoint.map (originalRightComparison Y₀) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀)) :=
  underlyingBasepointAdjunction_counit_original_word Y₀

/-- The iterated/horn readback and counit equation through the exact comparison. -/
example (Y₀ : PointedCGWH.{0, 0}) :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₀))
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₀)
        (hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
            ((π).obj Y₀))))
      (originalRightComparison Y₀) :=
  hornUnderlyingBasepointAdjunction_counit_original Y₀

example (Y₀ : PointedCGWH.{0, 0}) :
    hornUnderlyingBasepoint.map (originalRightComparison Y₀) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₀)) :=
  hornUnderlyingBasepointAdjunction_counit_original_word Y₀

end PointedCGWHUnderlyingBasepointOriginalCounitClient

end
