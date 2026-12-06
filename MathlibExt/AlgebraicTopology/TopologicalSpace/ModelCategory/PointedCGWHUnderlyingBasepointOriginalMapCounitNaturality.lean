/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointOriginalMapCounit

/-!
# Literal naturality of the original counit map and its derived points

For the original `Under.costar ⊣ Under.forget` adjunction, the original map
`f₀ : (Q (forget Y₀))₊ ⟶ Y₀` (free pointed space of the chosen cofibrant-replacement map, then
the original counit) is natural on nonidentity original pointed maps already at the point-set
level: for `g : Y₀ ⟶ Y₁`,
`(Q (forget g))₊ ≫ f₁ = f₀ ≫ g` in pointed CGWH spaces, by naturality of the chosen `Q`-map and
of the original counit.

The derived side differs: the source change of the original counit word square is the derived
free pointed space of the projected underlying map, which is the projection of `(Q (forget g))₊`
only because the chosen cofibrant replacement is functorial, and the derived points of the two
sides of the square are the projected curries of the two sides of the literal square read
through each frame's own original-to-derived comparison (actual, respectively iterated/horn).

No enriched invariance is asserted.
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

/-- The free pointed space of the chosen cofibrant replacement of the underlying map of `g`. -/
abbrev originalCounitSourceMap {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    originalCounitSource Y₀ ⟶ originalCounitSource Y₁ :=
  (Under.costar CGWH.point).map (cgwhGeneratedData.{u, v}.Q.map ((Under.forget CGWH.point).map g))

/-- The original counit map is natural at the point-set level. -/
theorem originalCounitMap_naturality {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    originalCounitSourceMap g ≫ originalCounitMap Y₁ = originalCounitMap Y₀ ≫ g := by
  have q := cgwhGeneratedData.{u, v}.q.naturality ((Under.forget CGWH.point).map g)
  have counit := basepointAdjunction.{u, v}.counit.naturality g
  simp only [Functor.id_map, Functor.comp_map] at q counit
  simp only [originalCounitSourceMap, originalCounitMap]
  rw [← Category.assoc, ← Functor.map_comp, q, Functor.map_comp, Category.assoc, counit,
    Category.assoc]

/-- The derived free pointed space of the projected underlying map of `g` is the projection of
`(Q (forget g))₊`. -/
theorem derivedBasepoint_map_forget {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) =
      (π).map (originalCounitSourceMap g) :=
  DerivedFunctorCoherence.left_map basepointAdjunction cgwhGeneratedData
    ((Under.forget CGWH.point).map g)

/-- The source side of the original counit word square is the projection of the source side of
the literal square. -/
theorem originalCounitWord_square_source {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫ originalCounitWord Y₁ =
      (π).map (originalCounitSourceMap g ≫ originalCounitMap Y₁) :=
  (congrArg (· ≫ originalCounitWord Y₁) (derivedBasepoint_map_forget g)).trans
    ((congrArg ((π).map (originalCounitSourceMap g) ≫ ·) (originalCounitWord_eq_map Y₁)).trans
      ((π).map_comp _ _).symm)

/-- The target side of the original counit word square is the projection of the target side of
the literal square. -/
theorem originalCounitWord_square_target {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    originalCounitWord Y₀ ≫ (π).map g = (π).map (originalCounitMap Y₀ ≫ g) :=
  (congrArg (· ≫ (π).map g) (originalCounitWord_eq_map Y₀)).trans ((π).map_comp _ _).symm

/-- The original counit word square is the projection of the literal point-set square. -/
theorem originalCounitWord_naturality_of_map {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫ originalCounitWord Y₁ =
      originalCounitWord Y₀ ≫ (π).map g :=
  (originalCounitWord_square_source g).trans
    ((congrArg (π).map (originalCounitMap_naturality g)).trans
      (originalCounitWord_square_target g).symm)

/-- In the actual frame, the point of the source side of the word square is the projected curry
of the source side of the literal square. -/
theorem ordinaryPointEquiv_originalCounitWord_square_source {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    ordinaryPointEquiv _ _
        (derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
          originalCounitWord Y₁) =
      (π).map (MonoidalClosed.curry' (originalCounitSourceMap g ≫ originalCounitMap Y₁)) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  (congrArg (ordinaryPointEquiv _ _) (originalCounitWord_square_source g)).trans
    (ordinaryPoint_map _)

/-- In the actual frame, the point of the target side of the word square is the projected curry
of the target side of the literal square. -/
theorem ordinaryPointEquiv_originalCounitWord_square_target {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀ ≫ g)) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  (congrArg (ordinaryPointEquiv _ _) (originalCounitWord_square_target g)).trans
    (ordinaryPoint_map _)

/-- In the iterated/horn frame, the compared point of the source side of the word square is the
same projected curry, read through the iterated/horn original-to-derived comparison. -/
theorem hornOrdinaryPointEquiv_originalCounitWord_square_source {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    ordinaryPointEquiv _ _
        (derivedBasepoint.map ((πC).map ((Under.forget CGWH.point).map g)) ≫
          originalCounitWord Y₁) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₁) =
      (π).map (MonoidalClosed.curry' (originalCounitSourceMap g ≫ originalCounitMap Y₁)) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  (hornOrdinaryPointEquiv_apply _).trans
    ((congrArg (ordinaryPoint iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility) (originalCounitWord_square_source g)).trans
        (hornOrdinaryPoint_map _))

/-- In the iterated/horn frame, the compared point of the target side of the word square is the
same projected curry, read through the iterated/horn original-to-derived comparison. -/
theorem hornOrdinaryPointEquiv_originalCounitWord_square_target {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    ordinaryPointEquiv _ _ (originalCounitWord Y₀ ≫ (π).map g) ≫
        hornChoiceMap (derivedBasepoint.obj ((πC).obj ((Under.forget CGWH.point).obj Y₀)))
          ((π).obj Y₁) =
      (π).map (MonoidalClosed.curry' (originalCounitMap Y₀ ≫ g)) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op (originalCounitSource Y₀))).app Y₁ :=
  (hornOrdinaryPointEquiv_apply _).trans
    ((congrArg (ordinaryPoint iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility) (originalCounitWord_square_target g)).trans
        (hornOrdinaryPoint_map _))

end PointedCGWH
