/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHUnderlyingCategoryEquivalence
public import MathlibExt.AlgebraicTopology.ModelCategory.UnderOverProperQuillen

/-!
# Transport of ordinary homotopy maps along the free pointed space Quillen adjunction

The free pointed space functor `Under.costar CGWH.point` is left Quillen, with the forgetful
functor as right adjoint. For a cofibrant CGWH space `A` and a pointed CGWH space `Y`, the
ordinary homotopy-class Hom equivalence of this Quillen adjunction identifies homotopy maps
`π(A₊) ⟶ πY` of pointed spaces with homotopy maps `πA ⟶ π(UY)` of CGWH spaces.

Composed with the native identifications of pointed homotopy maps with morphisms of the
underlying categories of the actual and the iterated/horn derived self-enrichments, this gives
two transports of points to CGWH homotopy maps. They agree through the replacement-choice
enriched comparison and its exact inverse, are natural in the pointed target, and on an original
pointed map `f : A₊ ⟶ Y` send the point `π(curry' f) ≫ (original map)` to `π` of the original
adjunct of `f`.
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

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The free pointed space and forgetful functors form a Quillen adjunction. -/
abbrev basepointAdjunction : Under.costar CGWH.point.{u, v} ⊣ Under.forget CGWH.point.{u, v} :=
  Under.costarAdjForget CGWH.point

instance basepointAdjunction_isQuillenAdjunction : basepointAdjunction.{u, v}.IsQuillenAdjunction :=
  Under.costarAdjForget_isQuillenAdjunction CGWH.point

/-- The derived self-enriched Hom of the actual pair from the free pointed space on `A`. -/
abbrev basepointHom (A : CGWH.{u, v}) (Y : PointedCGWH.{u, v}) : Ho :=
  ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
    selfHomClassCompatibility).obj (op ((π).obj ((Under.costar CGWH.point).obj A)))).obj
      ((π).obj Y)

/-- The derived self-enriched Hom of the iterated/horn pair from the free pointed space on `A`. -/
abbrev hornBasepointHom (A : CGWH.{u, v}) (Y : PointedCGWH.{u, v}) : Ho :=
  ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility).obj (op ((π).obj ((Under.costar CGWH.point).obj A)))).obj
      ((π).obj Y)

variable (A : CGWH.{u, v}) [IsCofibrant A]

/-- Points of the actual derived self-enriched Hom out of a free pointed space are homotopy maps
of CGWH spaces into the underlying space. -/
def pointHomTransport (Y : PointedCGWH.{u, v}) :
    (𝟙_ (Ho) ⟶ basepointHom A Y) ≃ ((πC).obj A ⟶ (πC).obj ((Under.forget CGWH.point).obj Y)) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  (ordinaryPointEquiv _ _).symm.trans (QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y)

/-- Points of the iterated/horn derived self-enriched Hom out of a free pointed space are
homotopy maps of CGWH spaces into the underlying space. -/
def hornPointHomTransport (Y : PointedCGWH.{u, v}) :
    (𝟙_ (Ho) ⟶ hornBasepointHom A Y) ≃
      ((πC).obj A ⟶ (πC).obj ((Under.forget CGWH.point).obj Y)) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  (hornOrdinaryPointEquiv _ _).symm.trans
    (QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y)

/-- On the point of an original pointed map, the transport is the original adjunct. -/
theorem pointHomTransport_map {Y : PointedCGWH.{u, v}}
    (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    pointHomTransport A Y ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  change QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y
    ((ordinaryPointEquiv _ _).symm _) = _
  rw [← ordinaryPoint_map f, ← ordinaryPointEquiv_apply, Equiv.symm_apply_apply,
    QuillenOrdinaryHoHom.homEquiv_map]

/-- On the iterated/horn point of an original pointed map, the transport is the original
adjunct. -/
theorem hornPointHomTransport_map {Y : PointedCGWH.{u, v}}
    (f : (Under.costar CGWH.point).obj A ⟶ Y) :
    hornPointHomTransport A Y ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op ((Under.costar CGWH.point).obj A))).app Y) =
      (πC).map (basepointAdjunction.homEquiv A Y f) := by
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  change QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y
    ((hornOrdinaryPointEquiv _ _).symm _) = _
  rw [← hornOrdinaryPoint_map f, ← hornOrdinaryPointEquiv_apply, Equiv.symm_apply_apply,
    QuillenOrdinaryHoHom.homEquiv_map]

/-- The two transports agree through the enriched comparison. -/
theorem hornPointHomTransport_choice {Y : PointedCGWH.{u, v}} (p : 𝟙_ (Ho) ⟶ basepointHom A Y) :
    hornPointHomTransport A Y (p ≫ hornChoiceMap _ _) = pointHomTransport A Y p := by
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  change QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y
      ((hornOrdinaryPointEquiv _ _).symm (p ≫ hornChoiceMap _ _)) =
    QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y ((ordinaryPointEquiv _ _).symm p)
  congr 1
  rw [Equiv.symm_apply_eq, ← ordinaryPointEquiv_comp_choice, Equiv.apply_symm_apply]

/-- The two transports agree through the exact inverse enriched comparison. -/
theorem pointHomTransport_inverse {Y : PointedCGWH.{u, v}}
    (p : 𝟙_ (Ho) ⟶ hornBasepointHom A Y) :
    pointHomTransport A Y (p ≫ hornChoiceInverseMap _ _) = hornPointHomTransport A Y p := by
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  change QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y
      ((ordinaryPointEquiv _ _).symm (p ≫ hornChoiceInverseMap _ _)) =
    QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y ((hornOrdinaryPointEquiv _ _).symm p)
  congr 1
  rw [Equiv.symm_apply_eq, ← hornOrdinaryPointEquiv_comp_inverse, Equiv.apply_symm_apply]

/-- The ordinary point of a composite with a projected original map is the point followed by
the action of the derived self-enriched Hom. -/
theorem ordinaryPointEquiv_comp {X Y Z : Ho} (h : X ⟶ Y) (g : Y ⟶ Z) :
    ordinaryPointEquiv X Z (h ≫ g) = ordinaryPointEquiv X Y h ≫
      ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
        selfHomClassCompatibility).obj (op X)).map g := by
  rw [ordinaryPointEquiv_apply, ordinaryPointEquiv_apply]
  unfold ordinaryPoint
  rw [Functor.map_comp, Category.assoc]

/-- The transport is natural in the pointed target. -/
theorem pointHomTransport_naturality {Y Y' : PointedCGWH.{u, v}} (g : Y ⟶ Y')
    (p : 𝟙_ (Ho) ⟶ basepointHom A Y) :
    pointHomTransport A Y' (p ≫ ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement
        fibrantReplacement selfHomClassCompatibility).obj (op _)).map ((π).map g)) =
      pointHomTransport A Y p ≫ (πC).map ((Under.forget CGWH.point).map g) := by
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  let _ : IsFibrant Y' := PointedCGWH.modelCategory.allObjectsFibrant Y'
  change QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y'
      ((ordinaryPointEquiv _ _).symm (p ≫ _)) =
    QuillenOrdinaryHoHom.homEquiv basepointAdjunction A Y ((ordinaryPointEquiv _ _).symm p) ≫ _
  rw [← QuillenOrdinaryHoHom.homEquiv_naturality_right]
  congr 1
  rw [Equiv.symm_apply_eq, ordinaryPointEquiv_comp, Equiv.apply_symm_apply]

end PointedCGWH
