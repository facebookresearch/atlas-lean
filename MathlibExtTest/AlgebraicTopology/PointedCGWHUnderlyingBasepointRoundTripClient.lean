/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointRoundTrip

/-!
# Client: reverse mate squares and round trips for the underlying free pointed space adjunctions

The reverse left square and reverse right comparison through the exact inverse comparison, their
mate, unit and counit equations, and the round trips in both directions are exercised, including
the agreement of the inverse equivalences on the image of an original pointed map.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointRoundTripClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The reverse right comparison is the mate of the reverse left square. -/
example :
    mateEquiv hornUnderlyingBasepointAdjunction underlyingBasepointAdjunction
      basepointLeftSquareInverse.{0, 0} = basepointRightComparisonInverse :=
  basepointRightComparisonInverse_eq_mate

/-- Both reverse squares have identity components. -/
example (X : HoC) (Y : HornUnderlying.{0, 0}) :
    basepointLeftSquareInverse.{0, 0}.app X = 𝟙 (underlyingBasepoint.obj X) ∧
      basepointRightComparisonInverse.app Y = 𝟙 (hornSpace Y) :=
  ⟨basepointLeftSquareInverse_app X, basepointRightComparisonInverse_app Y⟩

/-- The reverse unit and counit mate equations. -/
example (X : HoC) :
    (𝟭 HoC).map (hornUnderlyingBasepointAdjunction.{0, 0}.unit.app X) ≫
        basepointRightComparisonInverse.app (hornUnderlyingBasepoint.obj X) =
      underlyingBasepointAdjunction.unit.app X ≫
        underlyingUnderlyingSpace.map (basepointLeftSquareInverse.app X) :=
  basepointRightComparisonInverse_unit X

example (Y : HornUnderlying.{0, 0}) :
    underlyingBasepoint.map (basepointRightComparisonInverse.app Y) ≫
        underlyingBasepointAdjunction.counit.app
          (hornUnderlyingCategoryEquivalence.inverse.obj Y) =
      basepointLeftSquareInverse.app (hornUnderlyingUnderlyingSpace.obj Y) ≫
        hornUnderlyingCategoryEquivalence.inverse.map
          (hornUnderlyingBasepointAdjunction.counit.app Y) :=
  basepointRightComparisonInverse_counit Y

/-- The left round trips have identity components. -/
example (X : HoC) :
    (basepointLeftSquare.{0, 0} ≫ₕ basepointLeftSquareInverse).app X = 𝟙 _ ∧
      (basepointLeftSquareInverse.{0, 0} ≫ₕ basepointLeftSquare).app X = 𝟙 _ :=
  ⟨basepointLeftRoundTrip_app X, basepointLeftRoundTripInverse_app X⟩

/-- The right round trips have identity components on the derived underlying spaces. -/
example (Y : ActualUnderlying.{0, 0}) :
    @Eq (actualSpace Y ⟶ actualSpace Y)
      ((basepointRightComparison.{0, 0} ≫ᵥ basepointRightComparisonInverse).app Y)
      (𝟙 (actualSpace Y)) :=
  basepointRightRoundTrip_app Y

example (Y : HornUnderlying.{0, 0}) :
    @Eq (hornSpace Y ⟶ hornSpace Y)
      ((basepointRightComparisonInverse.{0, 0} ≫ᵥ basepointRightComparison).app Y)
      (𝟙 (hornSpace Y)) :=
  basepointRightRoundTripInverse_app Y

/-- The right round trips are the mates of the left round trips. -/
example :
    mateEquiv underlyingBasepointAdjunction underlyingBasepointAdjunction
        (basepointLeftSquare.{0, 0} ≫ₕ basepointLeftSquareInverse) =
      basepointRightComparison ≫ᵥ basepointRightComparisonInverse :=
  basepointRightRoundTrip_eq_mate

example :
    mateEquiv hornUnderlyingBasepointAdjunction hornUnderlyingBasepointAdjunction
        (basepointLeftSquareInverse.{0, 0} ≫ₕ basepointLeftSquare) =
      basepointRightComparisonInverse ≫ᵥ basepointRightComparison :=
  basepointRightRoundTripInverse_eq_mate

/-- The unit mate equation of the round trip, with the literal actual derived unit. -/
example (X : HoC) :
    (𝟭 HoC ⋙ 𝟭 HoC).map (underlyingBasepointAdjunction.{0, 0}.unit.app X) ≫
        (basepointRightComparison ≫ᵥ basepointRightComparisonInverse).app
          (underlyingBasepoint.obj X) =
      underlyingBasepointAdjunction.unit.app _ ≫
        underlyingUnderlyingSpace.map
          ((basepointLeftSquare ≫ₕ basepointLeftSquareInverse).app X) :=
  basepointRoundTrip_unit X

/-- On an original pointed map carried to the iterated/horn underlying category, the actual
inverse after the inverse comparison and the iterated/horn inverse agree. -/
example {Y₀ Y₁ : PointedCGWH.{0, 0}} (f : Y₀ ⟶ Y₁) :
    @Eq (hornTo ((π).obj Y₀) ⟶ hornTo ((π).obj Y₁))
      (actualInverseComparisonMap (hornUnderlyingEquivalence.functor.map ((π).map f)))
      (hornUnderlyingEquivalence.inverse.map
        (hornUnderlyingEquivalence.functor.map ((π).map f))) :=
  underlyingEquivalence_inverse_map_inverse _

end PointedCGWHUnderlyingBasepointRoundTripClient

end
