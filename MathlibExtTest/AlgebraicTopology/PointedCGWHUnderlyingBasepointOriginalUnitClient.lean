/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalUnit

/-!
# Client: the original unit read on the underlying pointed categories at a cofibrant space

At a cofibrant original CGWH space, the actual and iterated/horn underlying units factor through
the original unit word and the localized inverse of the left comparison, and both point
readbacks of an arbitrary map out of the derived free pointed space are computed.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

noncomputable section

namespace PointedCGWHUnderlyingBasepointOriginalUnitClient

open PointedCGWH ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The original unit word and the left comparison, spelled with the original
`Under.costar ⊣ Under.forget` unit and the chosen cofibrant-replacement map. -/
example (X₀ : CGWH.{0, 0}) :
    originalUnitWord X₀ =
      (πC).map ((Under.costarAdjForget CGWH.point).unit.app X₀) ≫
        (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
          ((Under.costar CGWH.point).obj X₀) :=
  rfl

example (X₀ : CGWH.{0, 0}) :
    originalLeftComparison X₀ =
      (π).map ((Under.costar CGWH.point).map (cgwhGeneratedData.{0, 0}.q.app X₀)) :=
  originalLeftComparison_eq X₀

/-- Without cofibrancy: the unit factorization through the left comparison. -/
example (X₀ : CGWH.{0, 0}) :
    derivedBasepointAdjunction.unit.app ((πC).obj X₀) ≫
        derivedUnderlyingSpace.map (originalLeftComparison X₀) =
      originalUnitWord X₀ :=
  derivedBasepointAdjunction_unit_original X₀

variable (X₀ : CGWH.{0, 0}) [IsCofibrant X₀]

/-- With cofibrancy of the same space: the inverse and both underlying units. -/
example : IsIso (originalLeftComparison X₀) := inferInstance

example :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)))
      (underlyingBasepointAdjunction.unit.app ((πC).obj X₀))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀))) :=
  underlyingBasepointAdjunction_unit_app_original X₀

example :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)))
      (hornUnderlyingBasepointAdjunction.unit.app ((πC).obj X₀))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀))) :=
  hornUnderlyingBasepointAdjunction_unit_app_original X₀

/-- The two point readbacks of an arbitrary map out of the derived free pointed space. -/
example {Y : Ho} (w : derivedBasepoint.obj ((πC).obj X₀) ⟶ Y) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj X₀) Y
        (actualPointHom _ Y (ordinaryPointEquiv _ _ w)) =
      originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ w) :=
  underlyingBasepointAdjunction_homEquiv_original X₀ w

example {Y : Ho} (w : derivedBasepoint.obj ((πC).obj X₀) ⟶ Y) :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj X₀) Y
        (hornPointHom _ Y (ordinaryPointEquiv _ _ w ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj X₀)) Y)))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ w)) :=
  hornUnderlyingBasepointAdjunction_homEquiv_original X₀ w

/-- At the left comparison itself, the readback is the original unit word. -/
example :
    derivedBasepointAdjunction.homEquiv _ _ (originalLeftComparison X₀) =
      originalUnitWord X₀ ≫
        derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ originalLeftComparison X₀) :=
  derivedBasepointAdjunction_homEquiv_original X₀ _

end PointedCGWHUnderlyingBasepointOriginalUnitClient

end
