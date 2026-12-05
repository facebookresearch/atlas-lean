/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalCounit

/-!
# Naturality of the original counit readback in an original pointed map

For the original `Under.costar ⊣ Under.forget` adjunction and an original pointed map
`g : Y₀ ⟶ Y₁`, the original counit word is natural: the derived free pointed space of the projected
underlying map followed by the word at `Y₁` is the word at `Y₀` followed by `π g`, using the
naturality of the left comparison and of the original counit.

Under the derived Hom bijection, and hence under the actual underlying and (through the exact
comparison, with the independent iterated/horn replacement records) the iterated/horn underlying
Hom bijections, the word at `Y₀` followed by `π g` corresponds both to the projected underlying
map followed by the right comparison at `Y₁` and to the right comparison at `Y₀` followed by the
derived underlying space of `π g`. Both comparisons are kept; no enriched invariance is asserted.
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

/-- The original counit word is natural in the original pointed space. -/
theorem originalCounitWord_naturality {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫ originalCounitWord Y₁ =
      originalCounitWord Y₀ ≫ (π).map g := by
  have left := (DerivedFunctorCoherence.leftComparison basepointAdjunction
    cgwhGeneratedData).naturality ((Under.forget CGWH.point).map g)
  have counit := basepointAdjunction.{u, v}.counit.naturality g
  simp only [Functor.comp_map, Functor.id_map] at left counit
  simp only [originalCounitWord]
  rw [← Category.assoc, left, Category.assoc, ← Functor.map_comp, counit, Functor.map_comp,
    Category.assoc]

/-- The right comparison is natural in the original pointed space. -/
theorem originalRightComparison_naturality {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ =
      originalRightComparison Y₀ ≫ derivedUnderlyingSpace.map ((π).map g) :=
  (DerivedFunctorCoherence.rightComparison basepointAdjunction pointedGeneratedData).naturality g

/-- Under the derived Hom bijection, the word at `Y₀` followed by `π g` is the right comparison at
`Y₀` followed by the derived underlying space of `π g`. -/
theorem derivedBasepointAdjunction_homEquiv_counit_original_comp {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      originalRightComparison Y₀ ≫ derivedUnderlyingSpace.map ((π).map g) :=
  (derivedBasepointAdjunction.homEquiv_naturality_right _ _).trans
    (congrArg (· ≫ derivedUnderlyingSpace.map ((π).map g))
      (derivedBasepointAdjunction_homEquiv_counit_original Y₀))

/-- Under the derived Hom bijection, the word at `Y₀` followed by `π g` is the projected
underlying map followed by the right comparison at `Y₁`. -/
theorem derivedBasepointAdjunction_homEquiv_counit_original_naturality
    {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepointAdjunction.homEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ :=
  (derivedBasepointAdjunction_homEquiv_counit_original_comp g).trans
    (originalRightComparison_naturality g).symm

/-- The source-side form: under the derived Hom bijection, the derived free pointed space of the
projected underlying map followed by the word at `Y₁` is the projected underlying map followed by
the right comparison at `Y₁`. -/
theorem derivedBasepointAdjunction_homEquiv_counit_original_source
    {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepointAdjunction.homEquiv _ _
        (derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
          originalCounitWord Y₁) =
      (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ :=
  (derivedBasepointAdjunction.homEquiv_naturality_left _ _).trans
    (congrArg ((πC).map ((Under.forget CGWH.point).map g) ≫ ·)
      (derivedBasepointAdjunction_homEquiv_counit_original Y₁))

/-- The actual underlying Hom bijection sends the point of the word at `Y₀` followed by `π g` to
the projected underlying map followed by the right comparison at `Y₁`. -/
theorem underlyingBasepointAdjunction_counit_original_naturality {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    underlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₁)
        (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g))) =
      (πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁ :=
  (underlyingBasepointAdjunction_homEquiv _ _ _).trans
    ((congrArg (derivedBasepointAdjunction.homEquiv _ _)
      ((ordinaryPointEquiv _ _).symm_apply_apply _)).trans
        (derivedBasepointAdjunction_homEquiv_counit_original_naturality g))

/-- Through the exact comparison, the iterated/horn underlying Hom bijection sends the compared
point of the word at `Y₀` followed by `π g` to the projected underlying map followed by the right
comparison at `Y₁`. -/
theorem hornUnderlyingBasepointAdjunction_counit_original_naturality
    {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    @Eq ((πC).obj ((Under.forget CGWH.point).obj Y₀) ⟶ derivedUnderlyingSpace.obj ((π).obj Y₁))
      (hornUnderlyingBasepointAdjunction.homEquiv ((πC).obj ((Under.forget CGWH.point).obj Y₀))
        ((π).obj Y₁)
        (hornPointHom _ ((π).obj Y₁)
          (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) ≫
            hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
              ((π).obj Y₁))))
      ((πC).map ((Under.forget CGWH.point).map g) ≫ originalRightComparison Y₁) :=
  (hornUnderlyingBasepointAdjunction_homEquiv_square _ _
    (actualPointHom _ _ (ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g)))).trans
      (underlyingBasepointAdjunction_counit_original_naturality g)

end PointedCGWH
