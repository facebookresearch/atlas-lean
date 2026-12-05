/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointLocalizedInverseRoundTripSource

/-!
# Client: the localized right inverse against the round-trip source maps

For an original pointed CGWH map `g`, the localized inverse of the right comparison cancels the
right comparison in the actual and iterated/horn round-trip source maps on either side.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointLocalizedInverseRoundTripSourceClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

variable {Y₀ Y₁ : PointedCGWH.{0, 0}} (g : Y₀ ⟶ Y₁)

/-- The round-trip source maps, spelled with the original right comparison. -/
example :
    roundTripSource g =
      ((πC).map ((Under.forget CGWH.point).map g) ≫
          (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
            Y₁) ≫
        (basepointRightComparison.{0, 0} ≫ᵥ basepointRightComparisonInverse).app ((π).obj Y₁) :=
  rfl

/-- The inverse against `h g`. -/
example :
    inv (originalRightComparison Y₀) ≫ originalNaturalityRight g =
      derivedUnderlyingSpace.map ((π).map g) :=
  inv_originalNaturalityRight g

example :
    originalNaturalityRight g ≫ inv (originalRightComparison Y₁) =
      (πC).map ((Under.forget CGWH.point).map g) :=
  originalNaturalityRight_inv g

/-- The inverse against the actual and iterated/horn round-trip source maps. -/
example :
    @Eq (derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
        actualSpace ((π).obj Y₁ : ActualUnderlying.{0, 0}))
      (invRoundTripSource g) (derivedUnderlyingSpace.map ((π).map g)) :=
  invRoundTripSource_eq g

example :
    @Eq (derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
        hornSpace ((π).obj Y₁ : HornUnderlying.{0, 0}))
      (invHornRoundTripSource g) (derivedUnderlyingSpace.map ((π).map g)) :=
  invHornRoundTripSource_eq g

example : roundTripSourceInv g = (πC).map ((Under.forget CGWH.point).map g) :=
  roundTripSourceInv_eq g

example : hornRoundTripSourceInv g = (πC).map ((Under.forget CGWH.point).map g) :=
  hornRoundTripSourceInv_eq g

/-- At the identity, the inverse against the actual round-trip source map is the identity. -/
example :
    @Eq (derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
        actualSpace ((π).obj Y₀ : ActualUnderlying.{0, 0}))
      (invRoundTripSource (𝟙 Y₀)) (derivedUnderlyingSpace.map ((π).map (𝟙 Y₀))) :=
  invRoundTripSource_eq (𝟙 Y₀)

end PointedCGWHUnderlyingBasepointLocalizedInverseRoundTripSourceClient

end
