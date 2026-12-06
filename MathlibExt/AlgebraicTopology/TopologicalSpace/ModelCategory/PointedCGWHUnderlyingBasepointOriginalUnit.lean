/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointChoice

/-!
# The original unit read on the underlying pointed categories at a cofibrant space

For the original `Under.costar ⊣ Under.forget` adjunction and an original CGWH space `X₀`, the
whole derived unit retains the original unit through both chosen comparisons
(`DerivedAdjunctionCoherence.unit_fac`): the derived unit at `πC X₀` followed by the derived
underlying space of the left comparison at `X₀` is the original unit word, the projected
original unit followed by the right comparison at `X₀₊`.

When `X₀` itself is cofibrant, the left comparison at `X₀` (the projected free pointed image of
the chosen cofibrant-replacement map) is invertible, and the derived unit at `πC X₀` is the
original unit word followed by the derived underlying space of its literal localized inverse.
Consequently, for every map `w` out of the derived free pointed space on `πC X₀`, the actual
underlying Hom bijection sends the point of `w` to the original unit word followed by the
derived underlying space of the inverse followed by `w`, and the iterated/horn underlying Hom
bijection (independent replacement records) sends the compared point of `w` to the same map.

The cofibrancy hypothesis is on the same original space `X₀`. No enriched invariance is
asserted.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The left comparison at an original CGWH space. -/
abbrev originalLeftComparison (X₀ : CGWH.{u, v}) :
    derivedBasepoint.obj ((πC).obj X₀) ⟶ (π).obj ((Under.costar CGWH.point).obj X₀) :=
  (DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app X₀

/-- The original unit word: the projected original unit followed by the right comparison at the
free pointed space. -/
abbrev originalUnitWord (X₀ : CGWH.{u, v}) :
    (πC).obj X₀ ⟶ derivedUnderlyingSpace.obj ((π).obj ((Under.costar CGWH.point).obj X₀)) :=
  (πC).map (basepointAdjunction.unit.app X₀) ≫
    (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app
      ((Under.costar CGWH.point).obj X₀)

/-- The left comparison at `X₀` is the projected free pointed image of the chosen
cofibrant-replacement map. -/
theorem originalLeftComparison_eq (X₀ : CGWH.{u, v}) :
    originalLeftComparison X₀ =
      (π).map ((Under.costar CGWH.point).map (cgwhGeneratedData.{u, v}.q.app X₀)) :=
  DerivedFunctorCoherence.leftComparison_app basepointAdjunction cgwhGeneratedData X₀

/-- The derived unit at `πC X₀` followed by the derived underlying space of the left comparison
is the original unit word. -/
theorem derivedBasepointAdjunction_unit_original (X₀ : CGWH.{u, v}) :
    derivedBasepointAdjunction.unit.app ((πC).obj X₀) ≫
        derivedUnderlyingSpace.map (originalLeftComparison X₀) =
      originalUnitWord X₀ :=
  DerivedAdjunctionCoherence.unit_fac basepointAdjunction cgwhGeneratedData pointedGeneratedData
    X₀

/-- At a cofibrant original space, the left comparison is invertible. -/
instance originalLeftComparison_isIso (X₀ : CGWH.{u, v}) [hX₀ : IsCofibrant X₀] :
    IsIso (originalLeftComparison X₀) :=
  DerivedFunctorCoherence.leftComparison_isIso basepointAdjunction cgwhGeneratedData X₀

/-- At a cofibrant original space, the derived unit is the original unit word followed by the
derived underlying space of the localized inverse of the left comparison. -/
theorem derivedBasepointAdjunction_unit_app_original (X₀ : CGWH.{u, v}) [hX₀ : IsCofibrant X₀] :
    derivedBasepointAdjunction.unit.app ((πC).obj X₀) =
      originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀)) := by
  have cancel : derivedUnderlyingSpace.map (originalLeftComparison X₀) ≫
      derivedUnderlyingSpace.map (inv (originalLeftComparison X₀)) = 𝟙 _ :=
    (derivedUnderlyingSpace.map_comp _ _).symm.trans
      ((congrArg derivedUnderlyingSpace.map (IsIso.hom_inv_id _)).trans
        (derivedUnderlyingSpace.map_id _))
  have split := congrArg (derivedBasepointAdjunction.unit.app ((πC).obj X₀) ≫ ·) cancel.symm
  have back := congrArg (· ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀)))
    (derivedBasepointAdjunction_unit_original X₀)
  exact (Category.comp_id _).symm.trans (split.trans ((Category.assoc _ _ _).symm.trans back))

/-- At a cofibrant original space, every derived adjunct out of `πC X₀` is the original unit word
followed by the derived underlying space of the inverse left comparison followed by the map. -/
theorem derivedBasepointAdjunction_homEquiv_original (X₀ : CGWH.{u, v}) [hX₀ : IsCofibrant X₀]
    {Y : Ho} (w : derivedBasepoint.obj ((πC).obj X₀) ⟶ Y) :
    derivedBasepointAdjunction.homEquiv _ _ w =
      originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ w) :=
  (derivedBasepointAdjunction.homEquiv_unit _ _ _).trans
    ((congrArg (· ≫ derivedUnderlyingSpace.map w)
      (derivedBasepointAdjunction_unit_app_original X₀)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (originalUnitWord X₀ ≫ ·) (derivedUnderlyingSpace.map_comp _ _).symm)))

/-- The actual underlying unit at a cofibrant original space. -/
theorem underlyingBasepointAdjunction_unit_app_original (X₀ : CGWH.{u, v})
    [hX₀ : IsCofibrant X₀] :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)))
      (underlyingBasepointAdjunction.unit.app ((πC).obj X₀))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀))) :=
  (underlyingBasepointAdjunction_unit_app _).trans (derivedBasepointAdjunction_unit_app_original X₀)

/-- The iterated/horn underlying unit at a cofibrant original space. -/
theorem hornUnderlyingBasepointAdjunction_unit_app_original (X₀ : CGWH.{u, v})
    [hX₀ : IsCofibrant X₀] :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj (derivedBasepoint.obj ((πC).obj X₀)))
      (hornUnderlyingBasepointAdjunction.unit.app ((πC).obj X₀))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀))) :=
  (hornUnderlyingBasepointAdjunction_unit_app _).trans
    (derivedBasepointAdjunction_unit_app_original X₀)

/-- The actual point readback at a cofibrant original space. -/
theorem underlyingBasepointAdjunction_homEquiv_original (X₀ : CGWH.{u, v}) [hX₀ : IsCofibrant X₀]
    {Y : Ho} (w : derivedBasepoint.obj ((πC).obj X₀) ⟶ Y) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj X₀) Y
        (actualPointHom _ Y (ordinaryPointEquiv _ _ w)) =
      originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ w) :=
  (underlyingBasepointAdjunction_homEquiv _ _ _).trans
    ((congrArg (derivedBasepointAdjunction.homEquiv _ _)
      ((ordinaryPointEquiv _ _).symm_apply_apply w)).trans
        (derivedBasepointAdjunction_homEquiv_original X₀ w))

/-- The iterated/horn point readback at a cofibrant original space, through the exact
comparison of the two underlying adjunctions. -/
theorem hornUnderlyingBasepointAdjunction_homEquiv_original (X₀ : CGWH.{u, v})
    [hX₀ : IsCofibrant X₀] {Y : Ho} (w : derivedBasepoint.obj ((πC).obj X₀) ⟶ Y) :
    @Eq ((πC).obj X₀ ⟶ derivedUnderlyingSpace.obj Y)
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj X₀) Y
        (hornPointHom _ Y (ordinaryPointEquiv _ _ w ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj X₀)) Y)))
      (originalUnitWord X₀ ≫ derivedUnderlyingSpace.map (inv (originalLeftComparison X₀) ≫ w)) :=
  (hornUnderlyingBasepointAdjunction_homEquiv_square _ _
    (actualPointHom _ Y (ordinaryPointEquiv _ _ w))).trans
      (underlyingBasepointAdjunction_homEquiv_original X₀ w)

end PointedCGWH
