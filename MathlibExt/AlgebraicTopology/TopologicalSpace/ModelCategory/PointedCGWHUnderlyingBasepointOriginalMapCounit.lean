/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointCounitLocalizedInverse

/-!
# The ordinary counits at an original pointed space as one original curried map

For the original `Under.costar ⊣ Under.forget` adjunction and an original pointed space `Y₀`, let
`f₀` be the original pointed map from the free pointed space on the chosen cofibrant replacement
of the underlying space of `Y₀`: the free pointed space of the chosen cofibrant-replacement map
followed by the original counit at `Y₀`. The original counit word at `Y₀` is the projection of
`f₀`.

Consequently the ordinary counit of the actual underlying adjunction at `π Y₀` is the actual free
pointed space of the localized inverse of the right comparison followed by the point
`π (curry' f₀)` read through the actual original-to-derived comparison, and the ordinary counit
of the iterated/horn underlying adjunction is the iterated/horn free pointed space of the same
inverse followed by the same `π (curry' f₀)` read through the iterated/horn original-to-derived
comparison (independent replacement records). Both frames consume the same original map.

Both original comparison maps are kept; no enriched invariance is asserted.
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

/-- The free pointed space on the chosen cofibrant replacement of the underlying space of `Y₀`. -/
abbrev originalCounitSource (Y₀ : PointedCGWH.{u, v}) : PointedCGWH.{u, v} :=
  (Under.costar CGWH.point).obj
    (cgwhGeneratedData.{u, v}.Q.obj ((Under.forget CGWH.point).obj Y₀))

/-- The original pointed map `f₀`: the free pointed space of the chosen cofibrant-replacement map
followed by the original counit at `Y₀`. -/
abbrev originalCounitMap (Y₀ : PointedCGWH.{u, v}) : originalCounitSource Y₀ ⟶ Y₀ :=
  (Under.costar CGWH.point).map
      (cgwhGeneratedData.{u, v}.q.app ((Under.forget CGWH.point).obj Y₀)) ≫
    basepointAdjunction.counit.app Y₀

/-- The original counit word is the projection of the original map `f₀`. -/
theorem originalCounitWord_eq_map (Y₀ : PointedCGWH.{u, v}) :
    originalCounitWord Y₀ = (π).map (originalCounitMap Y₀) :=
  (congrArg (· ≫ (π).map (basepointAdjunction.counit.app Y₀))
    (DerivedFunctorCoherence.leftComparison_app basepointAdjunction cgwhGeneratedData
      ((Under.forget CGWH.point).obj Y₀))).trans ((π).map_comp _ _).symm

/-- The actual point of the original counit word is the projected curry of `f₀` read through the
actual original-to-derived comparison. -/
theorem ordinaryPointEquiv_originalCounitWord (Y₀ : PointedCGWH.{u, v}) :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀ :=
  (congrArg (ordinaryPointEquiv _ _) (originalCounitWord_eq_map Y₀)).trans
    (ordinaryPoint_map (originalCounitMap Y₀))

/-- The compared iterated/horn point of the original counit word is the same projected curry of
`f₀` read through the iterated/horn original-to-derived comparison. -/
theorem hornOrdinaryPointEquiv_originalCounitWord (Y₀ : PointedCGWH.{u, v}) :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₀) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀ :=
  (hornOrdinaryPointEquiv_apply (originalCounitWord Y₀)).trans
    ((congrArg (ordinaryPoint iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility) (originalCounitWord_eq_map Y₀)).trans
        (hornOrdinaryPoint_map (originalCounitMap Y₀)))

/-- The ordinary counit of the actual underlying adjunction at `π Y₀` through the localized
inverse and the projected curry of the original map `f₀`. -/
theorem underlyingBasepointAdjunction_counit_app_originalMap (Y₀ : PointedCGWH.{u, v}) :
    underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPointHom _ ((π).obj Y₀)
          ((π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
            ((originalToDerived cofibrantReplacement fibrantReplacement
              selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀) :=
  (underlyingBasepointAdjunction_counit_app_original Y₀).trans
    (congrArg (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
      (congrArg (actualPointHom _ ((π).obj Y₀)) (ordinaryPointEquiv_originalCounitWord Y₀)))

/-- The ordinary counit of the iterated/horn underlying adjunction at `π Y₀` through the same
localized inverse and the same projected curry of `f₀`, read in the iterated/horn frame. -/
theorem hornUnderlyingBasepointAdjunction_counit_app_originalMap (Y₀ : PointedCGWH.{u, v}) :
    hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPointHom _ ((π).obj Y₀)
          ((π).map (MonoidalClosed.curry' (originalCounitMap Y₀)) ≫
            ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
              selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₀) :=
  (hornUnderlyingBasepointAdjunction_counit_app_original Y₀).trans
    (congrArg (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
      (congrArg (hornPointHom _ ((π).obj Y₀)) (hornOrdinaryPointEquiv_originalCounitWord Y₀)))

end PointedCGWH
