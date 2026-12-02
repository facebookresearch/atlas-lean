/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeSingleHom
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Free single-Hom adjunction

For an object type `O` and labels `x,y`, the functor freely generating a simplicial enrichment at
the Hom from `x` to `y` is left adjoint to Hom evaluation at `x,y`. Its unit is the length-one
generator map, and its counit evaluates free paths in the target enrichment. Both triangle
identities hold.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.FreeSingleHom

variable {O : Type u} (x y : O)

/-- For a simplicial map `f : X ⟶ Y` and labels `x,y`, the induced map of free single-Hom
enrichments, applying `f` to generators and extending to all finite paths. -/
def map {X Y : SSet.{u}} (f : X ⟶ Y) : object x y X ⟶ object x y Y :=
  extend x y X (object x y Y) (f ≫ generator x y Y)

/-- For a simplicial map `f : X ⟶ Y`, the generating map for `X` followed by the Hom map of its
free image equals `f` followed by the generating map for `Y`. -/
@[simp]
theorem generator_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    generator x y X ≫ homMap (map x y f) x y = f ≫ generator x y Y :=
  restrict_extend x y X (object x y Y) (f ≫ generator x y Y)

/-- For a simplicial map `f : X ⟶ Y` and fixed-object functor `F : object x y Y ⟶ D`, restriction
of `map x y f ≫ F` equals `f` followed by restriction of `F`. -/
theorem restrict_map_comp {X Y : SSet.{u}} (f : X ⟶ Y) (D : FixedObjects O)
    (F : object x y Y ⟶ D) :
    restrict x y X D (map x y f ≫ F) = f ≫ restrict x y Y D F := by
  rw [restrict_comp]
  change (generator x y X ≫ homMap (map x y f) x y) ≫ homMap F x y =
    f ≫ (generator x y Y ≫ homMap F x y)
  rw [generator_map, Category.assoc]

/-- For a simplicial set `X`, the free image of its identity map is the identity on `object x y
X`. -/
@[simp]
theorem map_id (X : SSet.{u}) : map x y (𝟙 X) = 𝟙 (object x y X) := by
  apply (homEquiv x y X (object x y X)).injective
  change restrict x y X (object x y X) (map x y (𝟙 X)) =
    restrict x y X (object x y X) (𝟙 _)
  rw [map, restrict_extend]
  simp only [restrict, homMap_id, Category.id_comp, Category.comp_id]

/-- For composable simplicial maps `f,g`, their free single-Hom images satisfy `map x y (f ≫ g) =
map x y f ≫ map x y g`. -/
@[simp]
theorem map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map x y (f ≫ g) = map x y f ≫ map x y g := by
  apply (homEquiv x y X (object x y Z)).injective
  change restrict x y X (object x y Z) (map x y (f ≫ g)) =
    restrict x y X (object x y Z) (map x y f ≫ map x y g)
  rw [restrict_map_comp]
  simp only [map, restrict_extend, Category.assoc]

/-- For labels `x,y : O`, the functor from simplicial sets to fixed-object enrichments freely
adjoining generators in the selected Hom object. -/
def functor : SSet.{u} ⥤ FixedObjects O where
  obj := object x y
  map := map x y
  map_id := map_id x y
  map_comp := map_comp x y

/-- For a simplicial map `f : X ⟶ Y`, fixed-object enrichment `D` and map `g : Y ⟶ hom D x y`,
free extension of `f ≫ g` equals `map x y f` followed by free extension of `g`. -/
theorem extend_precompose {X Y : SSet.{u}} (f : X ⟶ Y) (D : FixedObjects O)
    (g : Y ⟶ hom D x y) :
    extend x y X D (f ≫ g) = map x y f ≫ extend x y Y D g := by
  apply (homEquiv x y X D).injective
  change restrict x y X D (extend x y X D (f ≫ g)) =
    restrict x y X D (map x y f ≫ extend x y Y D g)
  rw [restrict_extend, restrict_map_comp, restrict_extend]

/-- For labels `x,y : O`, the free single-Hom functor is left adjoint to evaluation of the Hom
simplicial set at `x,y`. -/
def adjunction : functor x y ⊣ evaluation x y :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv x y
    homEquiv_naturality_left_symm := fun f g => extend_precompose x y f _ g
    homEquiv_naturality_right := fun F G => restrict_comp x y _ F G }

/-- For a simplicial set `X`, the free single-Hom adjunction unit at `X` equals its length-one
generator map. -/
theorem unit_app (X : SSet.{u}) :
    (adjunction x y).unit.app X = generator x y X := by
  change generator x y X ≫ homMap (𝟙 (object x y X)) x y = generator x y X
  rw [homMap_id, Category.comp_id]

/-- For a fixed-object enrichment `D`, the adjunction counit is free extension of the identity on
`hom D x y`, evaluating all free paths in `D`. -/
theorem counit_app (D : FixedObjects O) :
    (adjunction x y).counit.app D = extend x y (hom D x y) D (𝟙 _) := rfl

/-- For a simplicial set `X`, the free image of its generator map followed by the counit at
`object x y X` is the identity fixed-object functor. -/
theorem free_triangle (X : SSet.{u}) :
    (functor x y).map (generator x y X) ≫
      (adjunction x y).counit.app (object x y X) = 𝟙 (object x y X) := by
  have h := (adjunction x y).left_triangle_components X
  change map x y ((adjunction x y).unit.app X) ≫
    (adjunction x y).counit.app (object x y X) = 𝟙 (object x y X) at h
  rw [unit_app] at h
  exact h

/-- For a fixed-object enrichment `D`, the generator map of `hom D x y` followed by the Hom map of
the counit is the identity on `hom D x y`. -/
theorem hom_triangle (D : FixedObjects O) :
    generator x y (hom D x y) ≫
      homMap ((adjunction x y).counit.app D) x y = 𝟙 (hom D x y) := by
  have h := (adjunction x y).right_triangle_components D
  change (adjunction x y).unit.app (hom D x y) ≫
    homMap ((adjunction x y).counit.app D) x y = 𝟙 (hom D x y) at h
  rw [unit_app] at h
  exact h

end CategoryTheory.SimplicialEnrichment.FixedObjects.FreeSingleHom
