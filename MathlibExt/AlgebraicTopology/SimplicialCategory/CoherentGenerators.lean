/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentSimplex
import MathlibExt.AlgebraicTopology.SimplicialCategory.Presentation

/-!
# Generators of coherent realization

For a simplicial set `K`, the generating quiver has the vertices of `K` as objects. A Hom generator
from `x` to `y` consists of a simplex of `K`, two vertices with images `x,y`, and a simplex of the
Hom object between these vertices in the coherent simplex. Operators on the Hom simplex give the
simplicial structure of the generating quiver.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment

/-- For a simplex `σ` of `K` and vertex `i` of its coherent simplex, the vertex of `K` obtained by
restriction of `σ` to `i`. -/
def vertex (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i : coherentSimplex.{u} n) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ n i.as.down).op σ

/-- For a simplicial set `K`, simplex operator `f : n ⟶ m`, simplex `σ` of degree `m` and vertex
`i` of `n`, restricting `K.map f.op σ` to `i` equals restricting `σ` to the image of `i` under
`f`. -/
theorem vertex_operator (K : SSet.{u}) {n m : SimplexCategory} (f : n ⟶ m)
    (σ : K.obj (op m)) (i : coherentSimplex.{u} n) :
    vertex K (K.map f.op σ) i = vertex K σ ((coherentSimplexMap f).obj i) := by
  change K.map (SimplexCategory.const ⦋0⦌ n i.as.down).op (K.map f.op σ) = _
  rw [← CategoryTheory.comp_apply, ← K.map_comp]
  rfl

/-- For vertices `x,y` of `K` and a simplex degree `q`, a generating Hom simplex consists of an
outer simplex, its source and target vertices with images `x,y`, and a `q`-simplex of their
coherent Hom object. -/
structure Arrow (K : SSet.{u}) (x y : K _⦋0⦌) (q : SimplexCategoryᵒᵖ) where
  /-- The degree of the outer simplex of `K`. -/
  degree : SimplexCategory
  /-- The outer simplex of `K` in degree `degree`. -/
  simplex : K.obj (op degree)
  /-- The source vertex in the coherent simplex of degree `degree`. -/
  source : coherentSimplex.{u} degree
  /-- The target vertex in the coherent simplex of degree `degree`. -/
  target : coherentSimplex.{u} degree
  /-- The equation identifying the image of the source vertex with `x`. -/
  source_eq : vertex K simplex source = x
  /-- The equation identifying the image of the target vertex with `y`. -/
  target_eq : vertex K simplex target = y
  /-- A simplex in degree `q` of the coherent Hom from `source` to `target`. -/
  hom : (source ⟶[SSet.{u}] target).obj q

/-- For a simplex operator `f : q ⟶ r`, apply the coherent Hom functor to the Hom simplex of a
generator from `x` to `y` without changing its outer simplex or endpoint labels. -/
def Arrow.map {K : SSet.{u}} {x y : K _⦋0⦌} {q r : SimplexCategoryᵒᵖ}
    (f : q ⟶ r) (a : Arrow K x y q) : Arrow K x y r :=
  ⟨a.degree, a.simplex, a.source, a.target, a.source_eq, a.target_eq,
    (a.source ⟶[SSet.{u}] a.target).map f a.hom⟩

/-- For a simplicial set `K`, the simplicial quiver on its vertices whose Hom simplices are
coherent generators. -/
def generatingQuiver (K : SSet.{u}) : SimplicialQuiver.Data (K _⦋0⦌) where
  Hom x y := {
    obj := Arrow K x y
    map := fun f => ↾Arrow.map f
    map_id := fun q => by
      ext a
      cases a with
      | mk n σ i j hx hy a =>
          change Arrow.mk n σ i j hx hy ((i ⟶[SSet.{u}] j).map (𝟙 q) a) = Arrow.mk n σ i j hx hy a
          rw [(i ⟶[SSet.{u}] j).map_id]
          rfl
    map_comp := fun f g => by
      ext a
      cases a with
      | mk n σ i j hx hy a =>
          change Arrow.mk n σ i j hx hy ((i ⟶[SSet.{u}] j).map (f ≫ g) a) =
            Arrow.mk n σ i j hx hy ((i ⟶[SSet.{u}] j).map g ((i ⟶[SSet.{u}] j).map f a))
          rw [(i ⟶[SSet.{u}] j).map_comp]
          rfl }

/-- For a simplex `σ` of `K`, vertices `i,j`, equations identifying their images with `x,y`, and a
Hom simplex `a`, the corresponding generator in `generatingQuiver K`. -/
def arrow (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) {q : SimplexCategoryᵒᵖ}
    (a : (i ⟶[SSet.{u}] j).obj q) : ((generatingQuiver K).Hom x y).obj q :=
  ⟨n, σ, i, j, hx, hy, a⟩

/-- For a simplex `σ`, vertices `i,j`, endpoint equations `hx,hy` and a Hom simplex `a`, the
length-one free path containing the associated coherent generator. -/
def arrowPath (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) {q : SimplexCategoryᵒᵖ}
    (a : (i ⟶[SSet.{u}] j).obj q) : SimplicialQuiver.Path (generatingQuiver K) q x y :=
  @Quiver.Hom.toPath (K _⦋0⦌) (SimplicialQuiver.quiverAt (generatingQuiver K) q) x y
    (arrow K σ i j hx hy a)

/-- For a simplex operator `f : q ⟶ r` and a coherent generating path with Hom simplex `a`,
applying `mapPath` gives the generating path whose Hom simplex is `(i ⟶[SSet] j).map f a`. -/
theorem arrowPath_operator (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) {q r : SimplexCategoryᵒᵖ}
    (f : q ⟶ r) (a : (i ⟶[SSet.{u}] j).obj q) :
    SimplicialQuiver.mapPath (generatingQuiver K) f (arrowPath K σ i j hx hy a) =
      arrowPath K σ i j hx hy ((i ⟶[SSet.{u}] j).map f a) := rfl

end CategoryTheory.CoherentRealization
