/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointCounitSquareCompatibility

/-!
# Client: the ordinary counit square through the localized inverse and round-trip sources

For an original pointed CGWH map `g`, the actual and iterated/horn ordinary counit squares on the
image of `π g` are recovered from the localized inverse, the round-trip source maps and the
original counit naturality square.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointCounitSquareCompatibilityClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable {Y₀ Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁)

/-- The source of the square is the localized inverse followed by the actual round-trip source
map, spelled with both original comparisons. -/
example :
    invRoundTripSourceAt g =
      inv ((DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
          Y₀) ≫
        ((πC).map ((Under.forget CGWH.point).map g) ≫
          (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
            Y₁) ≫
        (basepointRightComparison.{0, 0} ≫ᵥ basepointRightComparisonInverse).app ((π).obj Y₁) :=
  rfl

/-- The original counit square in actual and compared iterated/horn points. -/
example :
    underlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
        (πC).map ((Under.forget CGWH.point).map g)) ≫ actualPoint (originalCounitWord Y₁) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPoint (originalCounitWord Y₀ ≫ (π).map g) :=
  actualPoint_original_square g

example :
    hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
        (πC).map ((Under.forget CGWH.point).map g)) ≫ hornPoint (originalCounitWord Y₁) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPoint (originalCounitWord Y₀ ≫ (π).map g) :=
  hornPoint_original_square g

/-- The two ordinary counit squares. -/
example :
    underlyingBasepoint.map (invRoundTripSourceAt g) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      underlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
        underlyingEquivalence.functor.map ((π).map g) :=
  underlyingBasepointAdjunction_counit_square_original g

example :
    hornUnderlyingBasepoint.map (invHornRoundTripSourceAt g) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
        hornUnderlyingEquivalence.functor.map ((π).map g) :=
  hornUnderlyingBasepointAdjunction_counit_square_original g

end PointedCGWHUnderlyingBasepointCounitSquareCompatibilityClient

end
