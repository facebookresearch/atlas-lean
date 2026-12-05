/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointCounitLocalizedInverse

/-!
# Client: the derived counit through the localized inverse of the right comparison

At an original pointed CGWH space, the right comparison is the projected original underlying
fibrant-replacement map and is invertible; the derived, actual underlying and iterated/horn
underlying counits factor through its literal localized inverse and the original counit word.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointCounitLocalizedInverseClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable (Y₀ : PointedCGWH.{0, 0})

/-- The point-set comparison and its localized inverse. -/
example :
    (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₀ =
      (πC).map ((Under.forget CGWH.point).map (pointedGeneratedData.{0, 0}.r.app Y₀)) :=
  originalRightComparison_eq Y₀

example : IsIso (originalRightComparison Y₀) := inferInstance

example :
    inv (originalRightComparison Y₀) ≫ originalRightComparison Y₀ = 𝟙 _ :=
  IsIso.inv_hom_id _

/-- The three counits at `π Y₀`. -/
example :
    derivedBasepointAdjunction.counit.app ((π).obj Y₀) =
      derivedBasepoint.map (inv (originalRightComparison Y₀)) ≫
        ((DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
            ((Under.forget CGWH.point).obj Y₀) ≫
          (π).map ((Under.costarAdjForget CGWH.point).counit.app Y₀)) :=
  derivedBasepointAdjunction_counit_app_original Y₀

example :
    underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀)) :=
  underlyingBasepointAdjunction_counit_app_original Y₀

example :
    hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
            ((π).obj Y₀)) :=
  hornUnderlyingBasepointAdjunction_counit_app_original Y₀

/-- Naturality of the inverse in an original pointed map. -/
example {Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁) :
    inv (originalRightComparison Y₀) ≫ (πC).map ((Under.forget CGWH.point).map g) =
      derivedUnderlyingSpace.map ((π).map g) ≫ inv (originalRightComparison Y₁) :=
  originalRightComparison_inv_naturality g

end PointedCGWHUnderlyingBasepointCounitLocalizedInverseClient

end
