/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.CategoryTheory.Enriched.EnrichedCat
import Mathlib.CategoryTheory.PathCategory.Basic
import MathlibExt.AlgebraicTopology.SimplicialCategory.ComputadRepresentation

/-!
# Free simplicial categories on quivers

For a simplicial quiver `Q` on an object type `O`, the free simplicial category has objects `O` and
finite paths of generating Hom simplices as its Hom simplices. Identities are empty paths and
composition is concatenation. Simplicial operators act on every edge. The associated computad with
singleton operator images gives an equivalent description through a change of vertex labels.

## References

- Clemens Berger and Ieke Moerdijk, *On the homotopy theory of enriched categories*, Section 3.3(e),
https://arxiv.org/abs/1201.2134.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialQuiver

/-- A simplicial quiver on an object type `O`, specified by a simplicial set of generating arrows
for each ordered pair of objects. -/
structure Data (O : Type u) where
  /-- The simplicial set of generating arrows from each vertex `x` to each vertex `y`. -/
  Hom : O → O → SSet.{u}

variable {O : Type u}

/-- For a simplicial quiver `Q`, the simplicial computad whose degreewise generators are the
arrows of `Q` and whose operator images are length-one paths. -/
def computad (Q : Data O) : SSet.SimplicialComputad.{u, u} O where
  generator n x y := (Q.Hom x y).obj n
  operator {n m} f {x y} a := SSet.SimplicialComputad.single ((Q.Hom x y).map f a)
  operator_id n {x y} a := by
    rw [(Q.Hom x y).map_id]
    rfl
  operator_comp {n m k} f g {x y} a := by
    rw [SSet.SimplicialComputad.pathMap_single, (Q.Hom x y).map_comp]
    rfl
  operator_epi := by
    intro n m f _ x y a
    exact ⟨(Q.Hom x y).map f a, rfl⟩

/-- For a simplicial quiver `Q` and degree `n`, the quiver on `O` whose arrows are degree-`n`
simplices of the generating Hom objects. -/
@[instance_reducible]
def quiverAt (Q : Data O) (n : SimplexCategoryᵒᵖ) : Quiver O where
  Hom x y := (Q.Hom x y).obj n

/-- For a simplicial quiver `Q`, degree `n` and vertices `x,y`, the type of finite paths of
generating arrows from `x` to `y` in degree `n`. -/
def Path (Q : Data O) (n : SimplexCategoryᵒᵖ) (x y : O) : Type u :=
  @Quiver.Path O (quiverAt Q n) x y

/-- For a simplicial quiver `Q` and simplex operator `f : n ⟶ m`, the identity-on-vertices
prefunctor applying `f` to each generating Hom simplex. -/
def operator (Q : Data O) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    @Prefunctor O (quiverAt Q n) O (quiverAt Q m) :=
  @Prefunctor.mk O (quiverAt Q n) O (quiverAt Q m) (fun x => x)
    (fun {x y} a => (Q.Hom x y).map f a)

/-- For a simplicial quiver `Q`, simplex operator `f : n ⟶ m` and path `p` in degree `n`, the path
obtained by applying `f` to each generating edge. -/
def mapPath (Q : Data O) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) {x y : O}
    (p : Path Q n x y) : Path Q m x y :=
  @Prefunctor.mapPath O (quiverAt Q n) O (quiverAt Q m) (operator Q f) x y p

/-- For a simplicial quiver `Q` and degree `n`, the prefunctor to the generating quiver of its
associated computad, wrapping each vertex label and preserving each arrow simplex. -/
def toComputadQuiver (Q : Data O) (n : SimplexCategoryᵒᵖ) :
    @Prefunctor O (quiverAt Q n)
      (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance :=
  @Prefunctor.mk O (quiverAt Q n)
    (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
    (fun x => ⟨x⟩) (fun {_x _y} a => a)

/-- For a simplicial quiver `Q` and degree `n`, the prefunctor from the generating quiver of its
associated computad, unwrapping each vertex label and preserving each arrow simplex. -/
def fromComputadQuiver (Q : Data O) (n : SimplexCategoryᵒᵖ) :
    @Prefunctor (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
      O (quiverAt Q n) :=
  @Prefunctor.mk (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
    O (quiverAt Q n) (fun x => x.label) (fun {_x _y} a => a)

/-- For a simplicial quiver `Q`, degree `n` and path `p` from `x` to `y`, the corresponding path
in its associated computad obtained by wrapping vertex labels. -/
def toNativePath (Q : Data O) (n : SimplexCategoryᵒᵖ) {x y : O} (p : Path Q n x y) :
    SSet.SimplicialComputad.Path ((computad Q).generator n) x y :=
  @Prefunctor.mapPath O (quiverAt Q n)
    (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
    (toComputadQuiver Q n) x y p

/-- For a simplicial quiver `Q`, degree `n` and a computad path from `x` to `y`, the corresponding
quiver path obtained by unwrapping vertex labels. -/
def fromNativePath (Q : Data O) (n : SimplexCategoryᵒᵖ) {x y : O}
    (p : SSet.SimplicialComputad.Path ((computad Q).generator n) x y) : Path Q n x y :=
  @Prefunctor.mapPath (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
    O (quiverAt Q n) (fromComputadQuiver Q n) ⟨x⟩ ⟨y⟩ p

/-- For a quiver path `p` in degree `n`, converting it to a computad path and back returns `p`. -/
theorem fromNativePath_toNativePath (Q : Data O) (n : SimplexCategoryᵒᵖ)
    {x y : O} (p : Path Q n x y) : fromNativePath Q n (toNativePath Q n p) = p := by
  let := quiverAt Q n
  induction p with
  | nil => rfl
  | cons p a ih =>
    change Quiver.Path.cons (fromNativePath Q n (toNativePath Q n p)) a = p.cons a
    rw [ih]

/-- For a path `p` in the computad associated to `Q`, converting it to a quiver path and back
returns `p`. -/
theorem toNativePath_fromNativePath (Q : Data O) (n : SimplexCategoryᵒᵖ)
    {x y : O} (p : SSet.SimplicialComputad.Path ((computad Q).generator n) x y) :
    toNativePath Q n (fromNativePath Q n p) = p := by
  suffices h : ∀ {a b : SSet.SimplicialComputad.Vertex ((computad Q).generator n)}
      (q : Quiver.Path a b), toNativePath Q n (fromNativePath Q n q) = q from h p
  intro a b q
  induction q with
  | nil => rfl
  | cons q g ih =>
    change Quiver.Path.cons (toNativePath Q n (fromNativePath Q n q)) g = q.cons g
    rw [ih]

/-- For a simplicial quiver `Q`, degree `n` and vertices `x,y`, the bijection between quiver paths
and paths in its associated computad, induced by wrapping and unwrapping vertex labels. -/
def nativePathEquiv (Q : Data O) (n : SimplexCategoryᵒᵖ) (x y : O) :
    Path Q n x y ≃ SSet.SimplicialComputad.Path ((computad Q).generator n) x y where
  toFun := toNativePath Q n
  invFun := fromNativePath Q n
  left_inv := fromNativePath_toNativePath Q n
  right_inv := toNativePath_fromNativePath Q n

/-- For composable quiver paths `p,q` in degree `n`, conversion to the associated computad
preserves their concatenation. -/
theorem toNativePath_comp (Q : Data O) (n : SimplexCategoryᵒᵖ) {x y z : O}
    (p : Path Q n x y) (q : Path Q n y z) :
    toNativePath Q n (@Quiver.Path.comp O (quiverAt Q n) x y z p q) =
      (toNativePath Q n p).comp (toNativePath Q n q) :=
  @Prefunctor.mapPath_comp O (quiverAt Q n)
    (SSet.SimplicialComputad.Vertex ((computad Q).generator n)) inferInstance
    (toComputadQuiver Q n) x y p z q

/-- For a simplex operator `f : n ⟶ m` and quiver path `p`, conversion to the associated computad
commutes with the action of `f` on paths. -/
theorem toNativePath_map (Q : Data O) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    {x y : O} (p : Path Q n x y) :
    toNativePath Q m (mapPath Q f p) = (computad Q).map f (toNativePath Q n p) := by
  let := quiverAt Q n
  induction p with
  | nil => rfl
  | @cons y z p a ih =>
    change Quiver.Path.cons (toNativePath Q m (mapPath Q f p)) ((Q.Hom y z).map f a) =
      Quiver.Path.cons ((computad Q).map f (toNativePath Q n p)) ((Q.Hom y z).map f a)
    rw [ih]

/-- For a simplicial quiver `Q` and path `p` in degree `n`, `mapPath Q (𝟙 n) p = p`. -/
theorem mapPath_id (Q : Data O) (n : SimplexCategoryᵒᵖ) {x y : O} (p : Path Q n x y) :
    mapPath Q (𝟙 n) p = p := by
  apply (nativePathEquiv Q n x y).injective
  exact (toNativePath_map Q (𝟙 n) p).trans ((computad Q).map_id n (toNativePath Q n p))

/-- For a simplicial quiver `Q`, composable simplex operators `f,g` and path `p`, `mapPath Q (f ≫
g) p = mapPath Q g (mapPath Q f p)`. -/
theorem mapPath_comp (Q : Data O) {n m k : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ k)
    {x y : O} (p : Path Q n x y) : mapPath Q (f ≫ g) p = mapPath Q g (mapPath Q f p) := by
  apply (nativePathEquiv Q k x y).injective
  change toNativePath Q k (mapPath Q (f ≫ g) p) = toNativePath Q k (mapPath Q g (mapPath Q f p))
  rw [toNativePath_map, (computad Q).map_comp, toNativePath_map, toNativePath_map]

/-- For a simplicial quiver `Q` and vertices `x,y`, the simplicial set whose simplices are finite
generating paths from `x` to `y`. -/
def freeHom (Q : Data O) (x y : O) : SSet.{u} where
  obj n := Path Q n x y
  map f := ↾fun p => mapPath Q f p
  map_id n := by
    ext p
    exact mapPath_id Q n p
  map_comp f g := by
    ext p
    exact mapPath_comp Q f g p

/-- For a simplicial quiver `Q` and vertices `x,y`, the isomorphism between its free Hom
simplicial set and the Hom simplicial set of its associated computad. -/
def freeHomIso (Q : Data O) (x y : O) : freeHom Q x y ≅ (computad Q).hom x y where
  hom :=
    { app n := ↾toNativePath Q n
      naturality := by
        intro n m f
        ext p
        exact toNativePath_map Q f p }
  inv :=
    { app n := ↾fromNativePath Q n
      naturality := by
        intro n m f
        ext p
        change SSet.SimplicialComputad.Path ((computad Q).generator n) x y at p
        apply (nativePathEquiv Q m x y).injective
        change toNativePath Q m (fromNativePath Q m ((computad Q).map f p)) =
          toNativePath Q m (mapPath Q f (fromNativePath Q n p))
        rw [toNativePath_map, toNativePath_fromNativePath, toNativePath_fromNativePath] }
  hom_inv_id := by
    ext n p
    exact fromNativePath_toNativePath Q n p
  inv_hom_id := by
    ext n p
    exact toNativePath_fromNativePath Q n p

/-- For a simplicial quiver `Q` and vertex `x`, the enriched identity map represented by the empty
path at `x` in every degree. -/
def freeId (Q : Data O) (x : O) : 𝟙_ SSet.{u} ⟶ freeHom Q x x where
  app n := ↾fun _ => @Quiver.Path.nil O (quiverAt Q n) x
  naturality n m f := by
    ext p
    rfl

/-- For a simplicial quiver `Q` and vertices `x,y,z`, the simplicial map from the product of the
free Homs at `x,y` and `y,z` to the free Hom at `x,z`, defined by path concatenation. -/
def freeComp (Q : Data O) (x y z : O) : freeHom Q x y ⊗ freeHom Q y z ⟶ freeHom Q x z where
  app n := ↾fun p => @Quiver.Path.comp O (quiverAt Q n) x y z p.1 p.2
  naturality n m f := by
    ext p
    exact (@Prefunctor.mapPath_comp O (quiverAt Q n) O (quiverAt Q m) (operator Q f) x y p.1
      z p.2).symm

/-- For a simplicial quiver `Q` on `O`, the simplicial enrichment on `O` with free path Hom
objects, empty-path identities and concatenation composition. -/
@[instance_reducible]
def freeEnrichment (Q : Data O) : EnrichedCategory SSet.{u} O where
  Hom := freeHom Q
  id := freeId Q
  comp := freeComp Q
  id_comp x y := by
    ext n p
    let : Quiver O := quiverAt Q n
    exact Quiver.Path.nil_comp p
  comp_id x y := by
    ext n p
    let : Quiver O := quiverAt Q n
    exact Quiver.Path.comp_nil p
  assoc w x y z := by
    ext n p
    let : Quiver O := quiverAt Q n
    exact Quiver.Path.comp_assoc p.1 p.2.1 p.2.2

/-- For a simplicial quiver `Q` on `O`, the bundled free simplicial category with object type `O`.
 -/
def free (Q : Data O) : EnrichedCat SSet.{u} := by
  letI : EnrichedCategory SSet.{u} O := freeEnrichment Q
  exact EnrichedCat.of SSet.{u} O

/-- For a simplicial quiver `Q`, the enriched functor from its free category to its associated
computad that wraps vertex labels and preserves path simplices. -/
def toComputad (Q : Data O) : EnrichedFunctor SSet.{u} (free Q) (computad Q).Object where
  obj x := ⟨x⟩
  map x y := (freeHomIso Q x y).hom
  map_id x := by
    ext n p
    rfl
  map_comp x y z := by
    ext n p
    exact toNativePath_comp Q n p.1 p.2

/-- For a simplicial quiver `Q`, the enriched functor from its associated computad to the free
category that unwraps vertex labels and preserves path simplices. -/
def fromComputad (Q : Data O) : EnrichedFunctor SSet.{u} (computad Q).Object (free Q) where
  obj x := x.label
  map x y := (freeHomIso Q x.label y.label).inv
  map_id x := by
    ext n p
    rfl
  map_comp x y z := by
    ext n p
    change SSet.SimplicialComputad.Path ((computad Q).generator n) x.label y.label ×
      SSet.SimplicialComputad.Path ((computad Q).generator n) y.label z.label at p
    apply (nativePathEquiv Q n x.label z.label).injective
    change toNativePath Q n (fromNativePath Q n (p.1.comp p.2)) =
      toNativePath Q n (@Quiver.Path.comp O (quiverAt Q n) x.label y.label z.label
        (fromNativePath Q n p.1) (fromNativePath Q n p.2))
    rw [toNativePath_comp, toNativePath_fromNativePath, toNativePath_fromNativePath,
      toNativePath_fromNativePath]

/-- For a simplicial quiver `Q` and vertices `x,y`, the simplicial map sending each generating
arrow to its length-one free path. -/
def generator (Q : Data O) (x y : O) : Q.Hom x y ⟶ freeHom Q x y where
  app n := ↾fun a => @Quiver.Hom.toPath O (quiverAt Q n) x y a
  naturality n m f := by
    ext a
    rfl

/-- For a simplicial quiver `Q`, degree `n` and finite path `p`, the number of generating arrows
in `p`. -/
def pathLength (Q : Data O) (n : SimplexCategoryᵒᵖ) {x y : O} (p : Path Q n x y) : ℕ :=
  @Quiver.Path.length O (quiverAt Q n) x y p

/-- For a generating arrow simplex `a` from `x` to `y` in degree `n`, its image under the free
generating map has path length one. -/
theorem generator_length (Q : Data O) (n : SimplexCategoryᵒᵖ) (x y : O) (a : (Q.Hom x y).obj n) :
    pathLength Q n ((generator Q x y).app n a) = 1 := rfl

end CategoryTheory.SimplicialQuiver
