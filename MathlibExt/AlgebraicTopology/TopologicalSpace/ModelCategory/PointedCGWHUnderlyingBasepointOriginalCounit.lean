/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointChoice

/-!
# The original counit read on the underlying pointed categories

For the original `Under.costar ⊣ Under.forget` adjunction between CGWH spaces and pointed CGWH
spaces, and an original pointed space `Y₀`, the whole derived counit retains the original counit
through both chosen comparisons (`DerivedAdjunctionCoherence.counit_fac`). Read on the actual
underlying category of the native derived self-enrichment:

* the actual underlying Hom bijection sends the point of the original counit word
  `leftComparison ≫ π(ε_{Y₀})` to the right comparison at `Y₀`;
* equivalently, the actual underlying free pointed space of the right comparison followed by the
  actual underlying counit is that point.

Through the existing exact comparison of the two underlying adjunctions, the iterated/horn Hom
bijection sends the compared point of the same word to the same right comparison, and the
iterated/horn counit equation follows. No enriched adjunction is asserted.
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

/-- The original counit word at a pointed space: the left comparison at its underlying space
followed by the projected original counit. -/
abbrev originalCounitWord (Y₀ : PointedCGWH.{u, v}) :
    derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)) ⟶ (π).obj Y₀ :=
  (DerivedFunctorCoherence.leftComparison basepointAdjunction cgwhGeneratedData).app
      ((Under.forget CGWH.point).obj Y₀) ≫
    (π).map (basepointAdjunction.counit.app Y₀)

/-- The right comparison at a pointed space. -/
abbrev originalRightComparison (Y₀ : PointedCGWH.{u, v}) :
    (πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₀) :=
  (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).app Y₀

/-- The derived Hom bijection sends the original counit word to the right comparison. This is the
whole derived counit factorization `DerivedAdjunctionCoherence.counit_fac`. -/
theorem derivedBasepointAdjunction_homEquiv_counit_original (Y₀ : PointedCGWH.{u, v}) :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀) =
      originalRightComparison Y₀ := by
  have fac := (DerivedAdjunctionCoherence.counit_fac basepointAdjunction cgwhGeneratedData
    pointedGeneratedData Y₀).symm
  exact (congrArg (derivedBasepointAdjunction.homEquiv _ _)
    (fac.trans (derivedBasepointAdjunction.homEquiv_counit _ _ _).symm)).trans
      (Equiv.apply_symm_apply _ _)

/-- The actual underlying Hom bijection sends the point of the original counit word to the right
comparison. -/
theorem underlyingBasepointAdjunction_counit_original (Y₀ : PointedCGWH.{u, v}) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₀)
        (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀))) =
      originalRightComparison Y₀ :=
  (underlyingBasepointAdjunction_homEquiv _ _ _).trans
    ((congrArg (derivedBasepointAdjunction.homEquiv _ _)
      ((ordinaryPointEquiv _ _).symm_apply_apply _)).trans
        (derivedBasepointAdjunction_homEquiv_counit_original Y₀))

/-- The actual underlying counit equation at an original pointed space: the actual underlying
free pointed space of the right comparison followed by the actual underlying counit is the point
of the original counit word. -/
theorem underlyingBasepointAdjunction_counit_original_word (Y₀ : PointedCGWH.{u, v}) :
    underlyingBasepoint.map (originalRightComparison Y₀) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀)) :=
  (underlyingBasepointAdjunction.homEquiv_counit _ _ _).symm.trans
    ((Equiv.symm_apply_eq _).2 (underlyingBasepointAdjunction_counit_original Y₀).symm)

/-- Through the exact comparison of the two underlying adjunctions, the iterated/horn Hom
bijection sends the compared point of the original counit word to the right comparison. -/
theorem hornUnderlyingBasepointAdjunction_counit_original (Y₀ : PointedCGWH.{u, v}) :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₀))
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₀)
        (hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
          hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
            ((π).obj Y₀))))
      (originalRightComparison Y₀) :=
  (hornUnderlyingBasepointAdjunction_homEquiv_square _ _
    (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀)))).trans
      (underlyingBasepointAdjunction_counit_original Y₀)

/-- The iterated/horn underlying counit equation at an original pointed space: the iterated/horn
underlying free pointed space of the right comparison followed by the iterated/horn underlying
counit is the compared point of the original counit word. -/
theorem hornUnderlyingBasepointAdjunction_counit_original_word (Y₀ : PointedCGWH.{u, v}) :
    hornUnderlyingBasepoint.map (originalRightComparison Y₀) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) =
      hornPointHom _ ((π).obj Y₀) (ordinaryPointEquiv _ _ (originalCounitWord Y₀) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₀)) :=
  (hornUnderlyingBasepointAdjunction.homEquiv_counit _ _ _).symm.trans
    ((Equiv.symm_apply_eq _).2 (hornUnderlyingBasepointAdjunction_counit_original Y₀).symm)

end PointedCGWH
