/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingBasepointLocalizedInverseRoundTripSource

/-!
# The ordinary counit square through the localized inverse and the round-trip source maps

For the original `Under.costar ⊣ Under.forget` adjunction and an original pointed map
`g : Y₀ ⟶ Y₁`, the ordinary counit square of the actual underlying adjunction on the image of
`π g` is recovered from three records: the factorization of the counit through the localized
inverse of the right comparison and the original counit word, the naturality of that inverse, and
the literal naturality square of the original counit word, with the source read as the
localized inverse followed by the actual round-trip source map. The same holds on the
iterated/horn underlying adjunction, with the iterated/horn round-trip source map and the
compared points (independent replacement records).

Both original comparison words and both chosen Q/R records are kept; no enriched invariance is
asserted.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory TwoSquare
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "πC" => MorphismProperty.Q (weakEquivalences CGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences CGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The actual point of a map out of a derived free pointed space. -/
abbrev actualPoint {X : HoC} {Y : Ho} (w : derivedBasepoint.obj X ⟶ Y) :
    underlyingBasepoint.obj X ⟶ (Y : ActualUnderlying.{u, v}) :=
  actualPointHom X Y (ordinaryPointEquiv _ _ w)

/-- The compared iterated/horn point of a map out of a derived free pointed space. -/
abbrev hornPoint {X : HoC} {Y : Ho} (w : derivedBasepoint.obj X ⟶ Y) :
    hornUnderlyingBasepoint.obj X ⟶ (Y : HornUnderlying.{u, v}) :=
  hornPointHom X Y (ordinaryPointEquiv _ _ w ≫ hornChoiceMap (derivedBasepoint.obj X) Y)

/-- The compared iterated/horn point is the iterated/horn ordinary point functor. -/
theorem hornPoint_eq {X : HoC} {Y : Ho} (w : derivedBasepoint.obj X ⟶ Y) :
    hornPoint.{u, v} w = hornUnderlyingEquivalence.functor.map w :=
  (hornUnderlyingEquivalence_functor_map w).symm

/-- Actual points are functorial in the source. -/
theorem actualPoint_comp_left {X X' : HoC} {Y : Ho} (a : X' ⟶ X)
    (w : derivedBasepoint.obj X ⟶ Y) :
    actualPoint.{u, v} (derivedBasepoint.map a ≫ w) =
      underlyingBasepoint.map a ≫ actualPoint w :=
  underlyingEquivalence.functor.map_comp (derivedBasepoint.map a) w

/-- Actual points are functorial in the target. -/
theorem actualPoint_comp_right {X : HoC} {Y Y' : Ho} (w : derivedBasepoint.obj X ⟶ Y)
    (b : Y ⟶ Y') :
    actualPoint.{u, v} (w ≫ b) = actualPoint w ≫ underlyingEquivalence.functor.map b :=
  underlyingEquivalence.functor.map_comp w b

/-- Compared iterated/horn points are functorial in the source. -/
theorem hornPoint_comp_left {X X' : HoC} {Y : Ho} (a : X' ⟶ X)
    (w : derivedBasepoint.obj X ⟶ Y) :
    hornPoint.{u, v} (derivedBasepoint.map a ≫ w) =
      hornUnderlyingBasepoint.map a ≫ hornPoint w :=
  (hornPoint_eq _).trans ((hornUnderlyingEquivalence.functor.map_comp _ _).trans
    (congrArg (hornUnderlyingBasepoint.map a ≫ ·) (hornPoint_eq w).symm))

/-- Compared iterated/horn points are functorial in the target. -/
theorem hornPoint_comp_right {X : HoC} {Y Y' : Ho} (w : derivedBasepoint.obj X ⟶ Y)
    (b : Y ⟶ Y') :
    hornPoint.{u, v} (w ≫ b) = hornPoint w ≫ hornUnderlyingEquivalence.functor.map b :=
  (hornPoint_eq _).trans ((hornUnderlyingEquivalence.functor.map_comp _ _).trans
    (congrArg (· ≫ hornUnderlyingEquivalence.functor.map b) (hornPoint_eq w).symm))

/-- The localized inverse at `Y₀` followed by the actual round-trip source map, read in the
derived underlying space of `π Y₁`. -/
abbrev invRoundTripSourceAt {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
      actualSpace ((π).obj Y₁ : ActualUnderlying.{u, v}) :=
  invRoundTripSource g

/-- The localized inverse at `Y₀` followed by the iterated/horn round-trip source map, read in
the derived underlying space of `π Y₁`. -/
abbrev invHornRoundTripSourceAt {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    derivedUnderlyingSpace.obj ((π).obj Y₀) ⟶
      hornSpace ((π).obj Y₁ : HornUnderlying.{u, v}) :=
  invHornRoundTripSource g

/-- The literal original counit square in actual points, through the localized inverse at `Y₀`:
the inverse followed by the projected underlying map of `g`, then the word at `Y₁`, equals the
inverse followed by the word at `Y₀` and `π g`. -/
theorem actualPoint_original_square {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    underlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
        (πC).map ((Under.forget CGWH.point).map g)) ≫ actualPoint (originalCounitWord Y₁) =
      underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        actualPoint (originalCounitWord Y₀ ≫ (π).map g) :=
  (congrArg (· ≫ actualPoint (originalCounitWord Y₁)) (underlyingBasepoint.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
        ((actualPoint_comp_left _ _).symm.trans
          (congrArg actualPoint (originalCounitWord_naturality g)))))

/-- The ordinary counit square of the actual underlying adjunction on the image of `π g`,
recovered from the counit factorization through the localized inverse, the inverse naturality,
the original counit square and the actual round-trip source map. -/
theorem underlyingBasepointAdjunction_counit_square_original {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    underlyingBasepoint.map (invRoundTripSourceAt g) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      underlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
        underlyingEquivalence.functor.map ((π).map g) := by
  have source : invRoundTripSourceAt g = derivedUnderlyingSpace.map ((π).map g) :=
    invRoundTripSource_eq g
  have target := underlyingBasepointAdjunction_counit_app_original Y₁
  have start := underlyingBasepointAdjunction_counit_app_original Y₀
  have inverse := originalRightComparison_inv_naturality g
  have s1 : underlyingBasepoint.map (invRoundTripSourceAt g) ≫
        underlyingBasepointAdjunction.counit.app ((π).obj Y₁)
      = underlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g)) ≫
          (underlyingBasepoint.map (inv (originalRightComparison Y₁)) ≫
            actualPoint (originalCounitWord Y₁)) := by
        rw [source, target]
  have s2 : underlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g)) ≫
          (underlyingBasepoint.map (inv (originalRightComparison Y₁)) ≫
            actualPoint (originalCounitWord Y₁))
      = underlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g) ≫
          inv (originalRightComparison Y₁)) ≫ actualPoint (originalCounitWord Y₁) :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ actualPoint (originalCounitWord Y₁))
            (underlyingBasepoint.map_comp _ _).symm)
  have s3 : underlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g) ≫
          inv (originalRightComparison Y₁)) ≫ actualPoint (originalCounitWord Y₁)
      = underlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
          (πC).map ((Under.forget CGWH.point).map g)) ≫
            actualPoint (originalCounitWord Y₁) :=
        congrArg (fun x => underlyingBasepoint.map x ≫ actualPoint (originalCounitWord Y₁))
          inverse.symm
  have s4 : underlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
          (πC).map ((Under.forget CGWH.point).map g)) ≫
            actualPoint (originalCounitWord Y₁)
      = underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          actualPoint (originalCounitWord Y₀ ≫ (π).map g) :=
        actualPoint_original_square g
  have s5 : underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          actualPoint (originalCounitWord Y₀ ≫ (π).map g)
      = (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          actualPoint (originalCounitWord Y₀)) ≫ underlyingEquivalence.functor.map ((π).map g) :=
        (congrArg (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
          (actualPoint_comp_right _ _)).trans (Category.assoc _ _ _).symm
  have s6 : (underlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          actualPoint (originalCounitWord Y₀)) ≫ underlyingEquivalence.functor.map ((π).map g)
      = underlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
          underlyingEquivalence.functor.map ((π).map g) :=
        congrArg (· ≫ underlyingEquivalence.functor.map ((π).map g)) start.symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- The literal original counit square in compared iterated/horn points, through the localized
inverse at `Y₀`. -/
theorem hornPoint_original_square {Y₀ Y₁ : PointedCGWH.{u, v}} (g : Y₀ ⟶ Y₁) :
    hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
        (πC).map ((Under.forget CGWH.point).map g)) ≫ hornPoint (originalCounitWord Y₁) =
      hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
        hornPoint (originalCounitWord Y₀ ≫ (π).map g) :=
  (congrArg (· ≫ hornPoint (originalCounitWord Y₁))
      (hornUnderlyingBasepoint.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
        ((hornPoint_comp_left _ _).symm.trans
          (congrArg hornPoint (originalCounitWord_naturality g)))))

/-- The ordinary counit square of the iterated/horn underlying adjunction on the iterated/horn
image of `π g`, recovered from the same records with the iterated/horn round-trip source map. -/
theorem hornUnderlyingBasepointAdjunction_counit_square_original {Y₀ Y₁ : PointedCGWH.{u, v}}
    (g : Y₀ ⟶ Y₁) :
    hornUnderlyingBasepoint.map (invHornRoundTripSourceAt g) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁) =
      hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
        hornUnderlyingEquivalence.functor.map ((π).map g) := by
  have source : invHornRoundTripSourceAt g = derivedUnderlyingSpace.map ((π).map g) :=
    invHornRoundTripSource_eq g
  have target := hornUnderlyingBasepointAdjunction_counit_app_original Y₁
  have start := hornUnderlyingBasepointAdjunction_counit_app_original Y₀
  have inverse := originalRightComparison_inv_naturality g
  have s1 : hornUnderlyingBasepoint.map (invHornRoundTripSourceAt g) ≫
        hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₁)
      = hornUnderlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g)) ≫
          (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₁)) ≫
            hornPoint (originalCounitWord Y₁)) := by
        rw [source, target]
  have s2 : hornUnderlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g)) ≫
          (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₁)) ≫
            hornPoint (originalCounitWord Y₁))
      = hornUnderlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g) ≫
          inv (originalRightComparison Y₁)) ≫ hornPoint (originalCounitWord Y₁) :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ hornPoint (originalCounitWord Y₁))
            (hornUnderlyingBasepoint.map_comp _ _).symm)
  have s3 : hornUnderlyingBasepoint.map (derivedUnderlyingSpace.map ((π).map g) ≫
          inv (originalRightComparison Y₁)) ≫ hornPoint (originalCounitWord Y₁)
      = hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
          (πC).map ((Under.forget CGWH.point).map g)) ≫
            hornPoint (originalCounitWord Y₁) :=
        congrArg (fun x => hornUnderlyingBasepoint.map x ≫ hornPoint (originalCounitWord Y₁))
          inverse.symm
  have s4 : hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀) ≫
          (πC).map ((Under.forget CGWH.point).map g)) ≫
            hornPoint (originalCounitWord Y₁)
      = hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          hornPoint (originalCounitWord Y₀ ≫ (π).map g) :=
        hornPoint_original_square g
  have s5 : hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          hornPoint (originalCounitWord Y₀ ≫ (π).map g)
      = (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          hornPoint (originalCounitWord Y₀)) ≫
            hornUnderlyingEquivalence.functor.map ((π).map g) :=
        (congrArg (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫ ·)
          (hornPoint_comp_right _ _)).trans (Category.assoc _ _ _).symm
  have s6 : (hornUnderlyingBasepoint.map (inv (originalRightComparison Y₀)) ≫
          hornPoint (originalCounitWord Y₀)) ≫
            hornUnderlyingEquivalence.functor.map ((π).map g)
      = hornUnderlyingBasepointAdjunction.counit.app ((π).obj Y₀) ≫
          hornUnderlyingEquivalence.functor.map ((π).map g) :=
        congrArg (· ≫ hornUnderlyingEquivalence.functor.map ((π).map g)) start.symm
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

end PointedCGWH
