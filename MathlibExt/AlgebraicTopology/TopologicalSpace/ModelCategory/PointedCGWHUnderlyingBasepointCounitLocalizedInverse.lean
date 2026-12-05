/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalCounitNaturality

/-!
# The derived counit through the localized inverse of the right comparison

Every pointed CGWH space is fibrant, so the right comparison at an original pointed space `Y₀`,
the projection of the original underlying map of the chosen fibrant replacement
`Y₀ ⟶ R Y₀`, is invertible in the CGWH homotopy category. Through its literal localized inverse:

* the derived counit at `π Y₀` is the derived free pointed space of the inverse followed by the
  original counit word;
* the actual underlying counit at `π Y₀` is the actual free pointed space of the inverse followed
  by the point of the word, and the iterated/horn underlying counit (independent replacement
  records) is the iterated/horn free pointed space of the inverse followed by the compared point;
* the inverse is natural in original pointed maps.

Both original comparison words are kept; no enriched invariance is asserted.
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

/-- The right comparison at an original pointed space is the projection of the original
underlying map of the chosen fibrant replacement. -/
theorem originalRightComparison_eq (Y₀ : PointedCGWH.{u, v}) :
    originalRightComparison Y₀ =
      (πC).map ((Under.forget CGWH.point).map (pointedGeneratedData.{u, v}.r.app Y₀)) :=
  DerivedFunctorCoherence.rightComparison_app basepointAdjunction pointedGeneratedData Y₀

/-- The right comparison at an original pointed space is invertible, every pointed CGWH space
being fibrant. -/
instance originalRightComparison_isIso (Y₀ : PointedCGWH.{u, v}) :
    IsIso (originalRightComparison Y₀) :=
  let _ : IsFibrant Y₀ := PointedCGWH.modelCategory.allObjectsFibrant Y₀
  DerivedFunctorCoherence.rightComparison_isIso basepointAdjunction pointedGeneratedData Y₀

/-- The derived counit at `π Y₀` is the derived free pointed space of the localized inverse of
the right comparison followed by the original counit word. -/
theorem derivedBasepointAdjunction_counit_app_original (Y₀ : PointedCGWH.{u, v}) :
    derivedBasepointAdjunction.counit.app ((π).obj Y₀) =
      derivedBasepoint.map (inv (originalRightComparison Y₀)) ≫ originalCounitWord Y₀ := by
  have cancel : derivedBasepoint.map (inv (originalRightComparison Y₀)) ≫
      derivedBasepoint.map (originalRightComparison Y₀) = 𝟙 _ :=
    (derivedBasepoint.map_comp _ _).symm.trans
      ((congrArg derivedBasepoint.map (IsIso.inv_hom_id _)).trans
        (derivedBasepoint.map_id _))
  have word := DerivedAdjunctionCoherence.counit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData Y₀
  have split :=
    congrArg (· ≫ derivedBasepointAdjunction.counit.app ((π).obj Y₀)) cancel.symm
  have back := congrArg (derivedBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·) word
  exact (Category.id_comp _).symm.trans (split.trans ((Category.assoc _ _ _).trans back))

/-- The actual underlying counit at `π Y₀` is the actual free pointed space of the localized
inverse followed by the point of the original counit word. -/
theorem underlyingBasepointAdjunction_counit_app_original (Y₀ : PointedCGWH.{u, v}) :
    underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀)) := by
  have cancel : underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
      underlyingBasepoint.map (originalRightComparison Y₀) = 𝟙 _ :=
    (underlyingBasepoint.map_comp _ _).symm.trans
      ((congrArg underlyingBasepoint.map (IsIso.inv_hom_id _)).trans
        (underlyingBasepoint.map_id _))
  have word := underlyingBasepointAdjunction_counit_original_word Y₀
  have split :=
    congrArg (· ≫ underlyingBasepointAdjunction.counit.app ((π).obj Y₀)) cancel.symm
  have back := congrArg (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·) word
  exact (Category.id_comp _).symm.trans (split.trans ((Category.assoc _ _ _).trans back))

/-- The iterated/horn underlying counit at `π Y₀` is the iterated/horn free pointed space of the
localized inverse followed by the compared point of the original counit word. -/
theorem hornUnderlyingBasepointAdjunction_counit_app_original (Y₀ : PointedCGWH.{u, v}) :
    hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
            ((π).obj Y₀)) := by
  have cancel : hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
      hornUnderlyingBasepoint.map (originalRightComparison Y₀) = 𝟙 _ :=
    (hornUnderlyingBasepoint.map_comp _ _).symm.trans
      ((congrArg hornUnderlyingBasepoint.map (IsIso.inv_hom_id _)).trans
        (hornUnderlyingBasepoint.map_id _))
  have word := hornUnderlyingBasepointAdjunction_counit_original_word Y₀
  have split :=
    congrArg (· ≫ hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀)) cancel.symm
  have back :=
    congrArg (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·) word
  exact (Category.id_comp _).symm.trans (split.trans ((Category.assoc _ _ _).trans back))

/-- The localized inverse of the right comparison is natural in original pointed maps. -/
theorem originalRightComparison_inv_naturality {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    inv (originalRightComparison Y₀) ≫ (πC).map ((Under.forget CGWH.point).map g) =
      derivedUnderlyingSpace.map ((π).map g) ≫ inv (originalRightComparison Y₁) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact originalRightComparison_naturality g

end PointedCGWH
