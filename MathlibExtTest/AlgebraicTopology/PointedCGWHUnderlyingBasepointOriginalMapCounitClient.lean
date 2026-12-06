/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalMapCounit

/-!
# Client: the ordinary counits at an original pointed space as one original curried map

The actual and iterated/horn ordinary counits at an original pointed CGWH space are the localized
inverse of the projected original fibrant-replacement map followed by the projected curry of one
original pointed map, read through each frame's original-to-derived comparison.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointOriginalMapCounitClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable (Y₀ : PointedCGWH.{0, 0})

/-- The original map: the free pointed space of the chosen cofibrant-replacement map, then the
original `Under.costar ⊣ Under.forget` counit. -/
example :
    originalCounitMap Y₀ =
      (Under.costar CGWH.point).map
          (cgwhGeneratedData.{0, 0}.q.app ((Under.forget CGWH.point).obj Y₀)) ≫
        (Under.costarAdjForget CGWH.point).counit.app Y₀ :=
  rfl

/-- The right comparison is the projected original fibrant-replacement map. -/
example :
    originalRightComparison Y₀ =
      (πC).map ((Under.forget CGWH.point).map (pointedGeneratedData.{0, 0}.r.app Y₀)) :=
  originalRightComparison_eq Y₀

/-- The word is the projection of the original map. -/
example : originalCounitWord Y₀ = (π).map (originalCounitMap Y₀) :=
  originalCounitWord_eq_map Y₀

/-- The actual and iterated/horn ordinary counits. -/
example :
    underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPointHom _ ((π).obj Y₀)
          ((π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀) :=
  underlyingBasepointAdjunction_counit_app_originalMap Y₀

example :
    hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPointHom _ ((π).obj Y₀)
          ((π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
            ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
              selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀) :=
  hornUnderlyingBasepointAdjunction_counit_app_originalMap Y₀

end PointedCGWHUnderlyingBasepointOriginalMapCounitClient

end
