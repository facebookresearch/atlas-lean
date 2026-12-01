/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentGenerators

/-!
# Presentation of coherent realization

For a simplicial set `K`, coherent realization is the simplicial category presented by its vertices
and coherent Hom generators. The relations identify coherent identities with empty paths, coherent
composition with concatenation, and generators related by an outer simplex operator. Each simplex of
`K` defines an enriched functor from its coherent simplex to this realization.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization
open SimplicialEnrichment SimplicialQuiver

/-- For a simplicial set `K`, the relations on generating paths that identify coherent identities
with empty paths, coherent composition with path concatenation, and restriction by a simplex
operator with its action on a coherent Hom simplex. -/
inductive Equations (K : SSet.{u}) :
    ∀ {q : SimplexCategoryᵒᵖ} {x y : K _⦋0⦌},
      Path (generatingQuiver K) q x y → Path (generatingQuiver K) q x y → Prop
  | identity (q : SimplexCategoryᵒᵖ) {n : SimplexCategory} (σ : K.obj (op n))
      (i : coherentSimplex.{u} n) {x : K _⦋0⦌} (hx : vertex K σ i = x) :
      Equations K (arrowPath K σ i i hx hx ((eId SSet.{u} i).app q PUnit.unit))
        (@Quiver.Path.nil (K _⦋0⦌) (quiverAt (generatingQuiver K) q) x)
  | composition (q : SimplexCategoryᵒᵖ) {n : SimplexCategory} (σ : K.obj (op n))
      (i j k : coherentSimplex.{u} n) {x y z : K _⦋0⦌}
      (hx : vertex K σ i = x) (hy : vertex K σ j = y) (hz : vertex K σ k = z)
      (a : (i ⟶[SSet.{u}] j).obj q) (b : (j ⟶[SSet.{u}] k).obj q) :
      Equations K (arrowPath K σ i k hx hz ((eComp SSet.{u} i j k).app q (a, b)))
        (@Quiver.Path.comp (K _⦋0⦌) (quiverAt (generatingQuiver K) q) x y z
          (arrowPath K σ i j hx hy a) (arrowPath K σ j k hy hz b))
  | operator (q : SimplexCategoryᵒᵖ) {n m : SimplexCategory} (f : n ⟶ m)
      (σ : K.obj (op m)) (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
      (hx : vertex K (K.map f.op σ) i = x) (hy : vertex K (K.map f.op σ) j = y)
      (a : (i ⟶[SSet.{u}] j).obj q) :
      Equations K (arrowPath K (K.map f.op σ) i j hx hy a)
        (arrowPath K σ ((coherentSimplexMap f).obj i) ((coherentSimplexMap f).obj j)
          ((vertex_operator K f σ i).symm.trans hx) ((vertex_operator K f σ j).symm.trans hy)
          (((coherentSimplexMap f).map i j).app q a))

/-- For a simplicial set `K`, the identity, composition and simplex-operator equations regarded as
relations on its generating quiver. -/
def relations (K : SSet.{u}) : Relations (generatingQuiver K) :=
  fun _ _ _ p q => Equations K p q

/-- For a simplicial set `K`, the simplicial category presented by its coherent generators and
relations, with the vertices of `K` as objects. -/
def realization (K : SSet.{u}) : Carrier.{u} := by
  letI := presentedEnrichment (relations K)
  exact SimplicialEnrichment.of (K _⦋0⦌)

/-- For vertices `x,y` of a simplicial set `K`, the Hom simplicial set from `x` to `y` in
`realization K`. -/
abbrev hom (K : SSet.{u}) (x y : K _⦋0⦌) : SSet.{u} :=
  presentedHom (relations K) x y

/-- For a simplex `σ` of `K`, vertices `i,j` and equations `vertex K σ i = x`, `vertex K σ j = y`,
the map from the coherent Hom between `i,j` to the realization Hom between `x,y`. -/
def simplexHom (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) {x y : K _⦋0⦌}
    (hx : vertex K σ i = x) (hy : vertex K σ j = y) :
    (i ⟶[SSet.{u}] j) ⟶ hom K x y where
  app q := ↾fun a => _root_.Quotient.mk _ (arrowPath K σ i j hx hy a)
  naturality q r f := by ext a; rfl

/-- For a simplex `σ` of `K` in degree `n`, the enriched functor from `coherentSimplex n` to
`realization K` defined by its vertices and coherent Hom generators. -/
def simplexInto (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n)) :
    coherentSimplex.{u} n ⟶ realization K where
  obj i := vertex K σ i
  map i j := simplexHom K σ i j rfl rfl
  map_id i := by
    ext q a
    exact _root_.Quotient.sound (Closure.relation (Equations.identity q σ i rfl))
  map_comp i j k := by
    ext q a
    exact _root_.Quotient.sound
      (Closure.relation (Equations.composition q σ i j k rfl rfl rfl a.1 a.2))

/-- For a simplex `σ` of `K` and vertex `i`, its insertion functor sends `i` to `vertex K σ i`. -/
theorem simplexInto_obj (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i : coherentSimplex.{u} n) : (simplexInto K σ).obj i = vertex K σ i := rfl

/-- For a simplex `σ` of `K`, vertices `i,j` and a Hom simplex `a` in degree `q`, the Hom map of
`simplexInto K σ` sends `a` to the quotient class of its length-one generating path. -/
theorem simplexInto_map (K : SSet.{u}) {n : SimplexCategory} (σ : K.obj (op n))
    (i j : coherentSimplex.{u} n) (q : SimplexCategoryᵒᵖ) (a : (i ⟶[SSet.{u}] j).obj q) :
    ((simplexInto K σ).map i j).app q a =
      _root_.Quotient.mk (congruence (relations K) q (vertex K σ i) (vertex K σ j))
        (arrowPath K σ i j rfl rfl a) := rfl

end CategoryTheory.CoherentRealization
