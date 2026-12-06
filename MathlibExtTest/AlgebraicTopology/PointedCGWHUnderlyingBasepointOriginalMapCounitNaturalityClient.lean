/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalMapCounitNaturality

/-!
# Client: literal naturality of the original counit map and its derived points

The point-set naturality square of the original counit map on a nonidentity pointed map, its
projection to the original counit word square, and the derived points of both sides in the
actual and iterated/horn frames.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointOriginalMapCounitNaturalityClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable {Y₀ Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁)

/-- The literal point-set square, spelled with the chosen `Q` and the original counit. -/
example :
    (Under.costar CGWH.point).map
          (cgwhGeneratedData.{0, 0}.Q.map ((Under.forget CGWH.point).map g)) ≫
        ((Under.costar CGWH.point).map
            (cgwhGeneratedData.{0, 0}.q.app ((Under.forget CGWH.point).obj Y₁)) ≫
          (Under.costarAdjForget CGWH.point).counit.app Y₁) =
      ((Under.costar CGWH.point).map
            (cgwhGeneratedData.{0, 0}.q.app ((Under.forget CGWH.point).obj Y₀)) ≫
          (Under.costarAdjForget CGWH.point).counit.app Y₀) ≫ g :=
  originalCounitMap_naturality g

/-- The derived source change and the word square as projections. -/
example :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) =
      (π).map (originalCounitSourceMap g) :=
  derivedBasepoint_map_forget g

example :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫ originalCounitWord Y₁ =
      originalCounitWord Y₀ ≫ (π).map g :=
  originalCounitWord_naturality_of_map g

/-- The derived points of both sides in the two frames. -/
example :
    ordinaryPointEquiv _ _
        (derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
          originalCounitWord Y₁) =
      (π).map (MonoidalClosed.curry' (originalCounitSourceMap g ≫ originalCounitMap Y₁)) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  ordinaryPointEquiv_originalCounitWord_square_source g

example :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀ ≫ g)) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  ordinaryPointEquiv_originalCounitWord_square_target g

example :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₁) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀ ≫ g)) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  hornOrdinaryPointEquiv_originalCounitWord_square_target g

end PointedCGWHUnderlyingBasepointOriginalMapCounitNaturalityClient

end
