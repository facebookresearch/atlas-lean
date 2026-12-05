/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointMate

/-!
# Client: the right comparison of the underlying free pointed space adjunctions is a mate

The left square and the right comparison between the actual and iterated/horn underlying free
pointed space adjunctions are exercised: the mate equation, the literal unit and counit
equations, and the agreement of the two inverse equivalences on original pointed maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointMateClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The right comparison is the mate of the left square. -/
example :
    mateEquiv underlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
      basepointLeftSquare.{0, 0} = basepointRightComparison :=
  basepointRightComparison_eq_mate

/-- The right comparison has identity components. -/
example (Y : ActualUnderlying.{0, 0}) :
    basepointRightComparison.app Y =
      𝟙 (derivedUnderlyingSpace.obj (actualTo Y)) :=
  rfl

/-- The left square has identity components. -/
example (X : HoC) : basepointLeftSquare.{0, 0}.app X = 𝟙 _ :=
  basepointLeftSquare_app X

/-- The unit mate equation. -/
example (X : HoC) :
    (𝟭 HoC).map (underlyingBasepointAdjunction.{0, 0}.unit.app X) ≫
        basepointRightComparison.app (underlyingBasepoint.obj X) =
      hornUnderlyingBasepointAdjunction.unit.app X ≫
        hornUnderlyingUnderlyingSpace.map (basepointLeftSquare.app X) :=
  basepointRightComparison_unit X

/-- The counit mate equation. -/
example (Y : ActualUnderlying.{0, 0}) :
    hornUnderlyingBasepoint.map (basepointRightComparison.app Y) ≫
        hornUnderlyingBasepointAdjunction.counit.app
          (hornUnderlyingCategoryEquivalence.functor.obj Y) =
      basepointLeftSquare.app (underlyingUnderlyingSpace.obj Y) ≫
        hornUnderlyingCategoryEquivalence.functor.map
          (underlyingBasepointAdjunction.counit.app Y) :=
  basepointRightComparison_counit Y

/-- On the image of an original pointed map, both inverse equivalences return the projected
original map. -/
example {Y₀ Y₁ : PointedCGWH.{0, 0}} (f : Y₀ ⟶ Y₁) :
    @Eq (((π).obj Y₀ : Ho) ⟶ (π).obj Y₁)
      (hornInverseComparisonMap (underlyingEquivalence.functor.map ((π).map f)))
      ((π).map f) := by
  refine (underlyingEquivalence_inverse_map_choice _).symm.trans ?_
  exact (ordinaryPointEquiv ((π).obj Y₀) ((π).obj Y₁)).symm_apply_apply ((π).map f)

end PointedCGWHUnderlyingBasepointMateClient

end
