/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Simplicial computads

A simplicial computad on an object type `O` has a family of atomic arrows in each simplicial degree.
Simplex operators send atoms to paths, and their action extends by substitution to all paths.
Degeneracy operators preserve atoms, whereas face operators may have composite path images. These
data define a simplicial enrichment whose degreewise categories are free path categories.

The object and generator universes are independent; the Hom universe is their maximum because paths
include intermediate object labels.

## References

- Emily Riehl, *Homotopy coherent structures*, arXiv:1801.07404v1, Definition II.1.1,
https://arxiv.org/abs/1801.07404v1.

- Emily Riehl and Dominic Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Section 2.1 of arXiv:1310.8279v4, https://arxiv.org/abs/1310.8279v4.
-/

@[expose] public section

universe u v

open CategoryTheory MonoidalCategory

namespace SSet.SimplicialComputad

variable {O : Type v} {G H K : O → O → Type u}

/-- For an arrow family `G` on an object type `O`, an object label equipped with that family of
atomic arrows. -/
structure Vertex (G : O → O → Type u) where
  /-- The underlying object label in `O`. -/
  label : O

instance (G : O → O → Type u) : Quiver.{u} (Vertex G) where
  Hom x y := G x.label y.label

/-- For an arrow family `G` on `O` and objects `x,y`, the type of finite paths from `x` to `y` in
the quiver of atomic arrows. -/
abbrev Path (G : O → O → Type u) (x y : O) :=
  Quiver.Path (Vertex.mk (G := G) x) (Vertex.mk (G := G) y)

/-- For an atomic arrow `g : G x y`, its length-one path from `x` to `y`. -/
def single {x y : O} (g : G x y) : Path G x y :=
  @Quiver.Hom.toPath (Vertex G) _ ⟨x⟩ ⟨y⟩ g

/-- For an assignment `f` of every `G`-atom to an `H`-path with the same endpoints, the extension
from `G`-paths to `H`-paths by concatenating the assigned paths. -/
def pathMap (f : ∀ {x y}, G x y → Path H x y) {x y : O} : Path G x y → Path H x y :=
  let φ : Vertex G ⥤q Paths (Vertex H) :=
    { obj := fun x => ⟨x.label⟩
      map := f }
  (Paths.lift φ).map

/-- For an atom-to-path assignment `f` and object `x`, its free extension sends the empty path at
`x` to the empty path. -/
theorem pathMap_nil (f : ∀ {x y}, G x y → Path H x y) (x : O) :
    pathMap f (Quiver.Path.nil : Path G x x) = Quiver.Path.nil := rfl

/-- For an atom-to-path assignment `f`, path `p : x ⟶ y` and atomic arrow `g : y ⟶ z`, the image
of `p.cons g` is `pathMap f p` concatenated with `f g`. -/
theorem pathMap_cons (f : ∀ {x y}, G x y → Path H x y) {x y z : O}
    (p : Path G x y) (g : G y z) :
    pathMap f (p.cons g) = (pathMap f p).comp (f g) := rfl

/-- For an atom-to-path assignment `f` and atomic arrow `g`, the image of `single g` under its
extension is `f g`. -/
theorem pathMap_single (f : ∀ {x y}, G x y → Path H x y) {x y : O} (g : G x y) :
    pathMap f (single g) = f g := by
  change Quiver.Path.nil.comp (f g) = f g
  exact Quiver.Path.nil_comp _

/-- For an atom-to-path assignment `f` and composable paths `p,q`, the image of `p.comp q` is the
concatenation of their images. -/
theorem pathMap_comp (f : ∀ {x y}, G x y → Path H x y) {x y z : O}
    (p : Path G x y) (q : Path G y z) :
    pathMap f (p.comp q) = (pathMap f p).comp (pathMap f q) := by
  let φ : Vertex G ⥤q Paths (Vertex H) :=
    { obj := fun x => ⟨x.label⟩
      map := f }
  exact (Paths.lift φ).map_comp p q

/-- For any path `p`, extension of the assignment sending each atom to its singleton path returns
`p`. -/
theorem pathMap_id {x y : O} (p : Path G x y) :
    pathMap (fun g => single g) p = p := by
  suffices h : ∀ {a b : Vertex G} (q : Quiver.Path a b),
      pathMap (fun g => single g) q = q from h p
  intro a b q
  induction q with
  | nil => rfl
  | cons p g ih =>
    rw [pathMap_cons, ih]
    rfl

/-- For atom-to-path assignments `f,g` that agree on every atomic arrow and any path `p`, `pathMap
f p = pathMap g p`. -/
theorem pathMap_congr (f g : ∀ {x y}, G x y → Path H x y)
    (h : ∀ {x y} (a : G x y), f a = g a) {x y : O} (p : Path G x y) :
    pathMap f p = pathMap g p := by
  suffices hh : ∀ {a b : Vertex G} (q : Quiver.Path a b),
      pathMap f q = pathMap g q from hh p
  intro a b q
  induction q with
  | nil => rfl
  | cons p a ih => rw [pathMap_cons, pathMap_cons, ih, h]

/-- For assignments `f` from `G`-atoms to `H`-paths and `g` from `H`-atoms to `K`-paths, applying
their extensions successively to a path equals extension of the assignment `a ↦ pathMap g (f
a)`. -/
theorem pathMap_pathMap (f : ∀ {x y}, G x y → Path H x y)
    (g : ∀ {x y}, H x y → Path K x y) {x y : O} (p : Path G x y) :
    pathMap g (pathMap f p) = pathMap (fun a => pathMap g (f a)) p := by
  suffices h : ∀ {a b : Vertex G} (q : Quiver.Path a b),
      pathMap g (pathMap f q) = pathMap (fun a => pathMap g (f a)) q from h p
  intro a b q
  induction q with
  | nil => rfl
  | cons p a ih =>
    rw [pathMap_cons, pathMap_comp, ih, pathMap_cons]

end SSet.SimplicialComputad

namespace SSet

/-- A simplicial computad on `O`: atomic arrows in each degree and operator images as paths,
satisfying the identity and composition laws and sending atoms to atoms under every operator
opposite to an epimorphism of the simplex category. -/
structure SimplicialComputad (O : Type v) where
  /-- The family of atomic arrows from each object to each object in every simplicial degree. -/
  generator : SimplexCategoryᵒᵖ → O → O → Type u
  /-- For a simplex operator `θ : Δ ⟶ Δ′`, the path in the target degree assigned to each
  source-degree atom, with the same endpoints. -/
  operator {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') {x y : O} :
    generator Δ x y → SimplicialComputad.Path (generator Δ') x y
  /-- For every degree `Δ` and atomic arrow `g`, the identity operator assigns the singleton path
  `single g`. -/
  operator_id (Δ : SimplexCategoryᵒᵖ) {x y : O} (g : generator Δ x y) :
    operator (𝟙 Δ) g = SimplicialComputad.single g
  /-- For composable simplex operators `θ,φ` and atomic arrow `g`, the path assigned by `θ ≫ φ` is
  obtained by substituting the `φ`-images of its atoms into the `θ`-image of `g`. -/
  operator_comp {Δ Δ' Δ'' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (φ : Δ' ⟶ Δ'')
      {x y : O} (g : generator Δ x y) :
    operator (θ ≫ φ) g =
      SimplicialComputad.pathMap (operator φ) (operator θ g)
  /-- For a simplex operator `θ : Δ ⟶ Δ′` whose opposite is an epimorphism, every source-degree
  atom has a singleton atomic path as its image. -/
  operator_epi {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') [Epi θ.unop]
      {x y : O} (g : generator Δ x y) :
    ∃ g' : generator Δ' x y, operator θ g = SimplicialComputad.single g'

namespace SimplicialComputad

variable {O : Type v} (A : SimplicialComputad.{u, v} O)

/-- For a computad `A`, simplex operator `θ : Δ ⟶ Δ′` with `Epi θ.unop` and atomic arrow `g`, the
path `A.operator θ g` has length one. -/
theorem operator_epi_length {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') [Epi θ.unop]
    {x y : O} (g : A.generator Δ x y) : (A.operator θ g).length = 1 := by
  obtain ⟨g', h⟩ := A.operator_epi θ g
  rw [h]
  rfl

/-- For a computad `A` and simplex operator `θ : Δ ⟶ Δ′`, the operator on all paths obtained by
substituting the prescribed image of each atom. -/
def map {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') {x y : O} :
    Path (A.generator Δ) x y → Path (A.generator Δ') x y :=
  pathMap (A.operator θ)

/-- For a computad `A`, degree `Δ` and path `p`, its identity operator satisfies `A.map (𝟙 Δ) p =
p`. -/
theorem map_id (Δ : SimplexCategoryᵒᵖ) {x y : O} (p : Path (A.generator Δ) x y) :
    A.map (𝟙 Δ) p = p :=
  (pathMap_congr _ _ (fun g => A.operator_id Δ g) p).trans (pathMap_id p)

/-- For a computad `A`, composable simplex operators `θ,φ` and path `p`, `A.map (θ ≫ φ) p = A.map
φ (A.map θ p)`. -/
theorem map_comp {Δ Δ' Δ'' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (φ : Δ' ⟶ Δ'')
    {x y : O} (p : Path (A.generator Δ) x y) :
    A.map (θ ≫ φ) p = A.map φ (A.map θ p) := by
  exact (pathMap_congr _ _ (fun g => A.operator_comp θ φ g) p).trans
    (pathMap_pathMap (A.operator θ) (A.operator φ) p).symm

/-- For a computad `A` and objects `x,y`, the Hom simplicial set whose degreewise simplices are
atomic paths from `x` to `y` and whose operators substitute prescribed atomic images. -/
def hom (x y : O) : SSet.{max u v} where
  obj Δ := Path (A.generator Δ) x y
  map θ := ↾A.map θ
  map_id Δ := by
    ext p
    exact A.map_id Δ p
  map_comp θ φ := by
    ext p
    exact A.map_comp θ φ p

/-- For a computad `A`, an object of its enriched category, represented by an object label. -/
structure Object (A : SimplicialComputad.{u, v} O) where
  /-- The underlying object label in `O`. -/
  label : O

/-- For a simplicial computad `A`, the simplicial enrichment on its object labels with path Hom
simplicial sets, empty-path identities and concatenation composition. -/
instance : EnrichedCategory SSet.{max u v} A.Object where
  Hom x y := A.hom x.label y.label
  id x :=
    { app Δ := ↾fun _ => Quiver.Path.nil
      naturality := by
        intro Δ Δ' θ
        ext p
        rfl }
  comp x y z :=
    { app Δ := ↾fun p => p.1.comp p.2
      naturality := by
        intro Δ Δ' θ
        ext p
        exact (pathMap_comp (A.operator θ) p.1 p.2).symm }
  id_comp x y := by
    ext Δ p
    exact Quiver.Path.nil_comp p
  comp_id x y := by
    ext Δ p
    rfl
  assoc w x y z := by
    ext Δ p
    exact Quiver.Path.comp_assoc p.1 p.2.1 p.2.2

end SimplicialComputad

end SSet
