/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeComputad
public import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategory

/-!
# Representations of simplicial computads

For a simplicial computad `A` on objects `O` and a category `C` enriched over `SSet.{max u w}`, an
assignment specifies target objects and images of atomic arrows, compatible with the prescribed
simplex-operator path images. Evaluation extends it to an enriched functor `A.Object ⟶ C`.
Restriction to atoms and extension by path evaluation are inverse.

## References

- Emily Riehl and Dominic Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Section 2.1, https://arxiv.org/abs/1310.8279.
-/

@[expose] public section

universe u v w

open CategoryTheory MonoidalCategory

namespace SSet.SimplicialComputad

variable {O : Type w} {C : Type v} [EnrichedCategory SSet.{max u w} C]
  {G H : O → O → Type u}

/-- For an arrow family `G` on `O`, a simplicially enriched category `C`, object function `a : O →
C`, degree `Δ` and values `g` of the atomic arrows in that degree, evaluate each finite
`G`-path by identities and enriched composition in `C`. -/
def evaluate (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) {x y : O} :
    Path G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ :=
  let φ : Vertex G ⥤q ScalarObject C Δ :=
    { obj := fun x => ⟨a x.label⟩
      map := g }
  (Paths.lift φ).map

/-- For an object function `a`, degree `Δ`, atomic values `g` and object `x`, evaluation of the
empty path is the degree-`Δ` enriched identity at `a x`. -/
theorem evaluate_nil (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) (x : O) :
    evaluate a Δ g (Quiver.Path.nil : Path G x x) =
      (eId SSet.{max u w} (a x)).app Δ PUnit.unit := rfl

/-- For an object function `a`, degree `Δ`, atomic values `g`, path `p : x ⟶ y` and atomic arrow
`e : y ⟶ z`, evaluation of `p.cons e` is the enriched composite of the evaluation of `p` and
`g e`. -/
theorem evaluate_cons (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) {x y z : O}
    (p : Path G x y) (e : G y z) :
    evaluate a Δ g (p.cons e) =
      (eComp SSet.{max u w} (a x) (a y) (a z)).app Δ ⟨evaluate a Δ g p, g e⟩ := rfl

/-- For an object function `a`, degree `Δ`, atomic values `g` and atomic arrow `e`, evaluation of
its singleton path equals `g e`. -/
theorem evaluate_single (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) {x y : O} (e : G x y) :
    evaluate a Δ g (single e) = g e := by
  let φ : Vertex G ⥤q ScalarObject C Δ :=
    { obj := fun x => ⟨a x.label⟩
      map := g }
  exact Paths.lift_toPath φ e

/-- For an object function `a`, degree `Δ`, atomic values `g` and composable paths `p,q`,
evaluation of `p.comp q` is the enriched composite of their evaluations. -/
theorem evaluate_comp (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) {x y z : O}
    (p : Path G x y) (q : Path G y z) :
    evaluate a Δ g (p.comp q) =
      (eComp SSet.{max u w} (a x) (a y) (a z)).app Δ ⟨evaluate a Δ g p, evaluate a Δ g q⟩ := by
  let φ : Vertex G ⥤q ScalarObject C Δ :=
    { obj := fun x => ⟨a x.label⟩
      map := g }
  exact (Paths.lift φ).map_comp p q

/-- For an object function `a`, degree `Δ` and atomic-value assignments `g,h` that agree on every
atomic arrow, their evaluations agree on every finite path. -/
theorem evaluate_congr (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g h : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ)
    (e : ∀ {x y} (p : G x y), g p = h p) {x y : O} (p : Path G x y) :
    evaluate a Δ g p = evaluate a Δ h p := by
  suffices hh : ∀ {x y : Vertex G} (p : Quiver.Path x y),
      evaluate a Δ g p = evaluate a Δ h p from hh p
  intro x y p
  induction p with
  | nil => rfl
  | cons p f ih => rw [evaluate_cons, evaluate_cons, ih, e]

/-- For an object function `a`, degree `Δ`, values `g` of the arrows of `H` and an assignment `f`
of `G`-arrows to `H`-paths, evaluating `pathMap f p` equals evaluating `p` with each atom
assigned the evaluation of its path image under `f`. -/
theorem evaluate_pathMap (a : O → C) (Δ : SimplexCategoryᵒᵖ)
    (g : ∀ {x y}, H x y → (a x ⟶[SSet.{max u w}] a y).obj Δ)
    (f : ∀ {x y}, G x y → Path H x y) {x y : O} (p : Path G x y) :
    evaluate a Δ g (pathMap f p) =
      evaluate a Δ (fun e => evaluate a Δ g (f e)) p := by
  suffices hh : ∀ {x y : Vertex G} (p : Quiver.Path x y),
      evaluate a Δ g (pathMap f p) =
        evaluate a Δ (fun e => evaluate a Δ g (f e)) p from hh p
  intro x y p
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [pathMap_cons, evaluate_comp, ih, evaluate_cons]

/-- For an object function `a`, simplex operator `θ : Δ ⟶ Δ′`, atomic values `g` and a path `p`,
applying the target Hom operator to its evaluation equals evaluating `p` with atomic values
obtained by applying that operator to `g`. -/
theorem evaluate_scalar (a : O → C) {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (g : ∀ {x y}, G x y → (a x ⟶[SSet.{max u w}] a y).obj Δ) {x y : O} (p : Path G x y) :
    (a x ⟶[SSet.{max u w}] a y).map θ (evaluate a Δ g p) =
      evaluate a Δ' (fun {x y} e => (a x ⟶[SSet.{max u w}] a y).map θ (g e)) p := by
  suffices hh : ∀ {x y : Vertex G} (p : Quiver.Path x y),
      (a x.label ⟶[SSet.{max u w}] a y.label).map θ (evaluate a Δ g p) =
        evaluate a Δ' (fun {x y} e => (a x ⟶[SSet.{max u w}] a y).map θ (g e)) p from hh p
  intro x y p
  induction p with
  | nil => exact (scalarOperator (C := C) θ).map_id ⟨a x.label⟩
  | @cons y z p e ih =>
    rw [evaluate_cons, evaluate_cons]
    have h := (scalarOperator (C := C) θ).map_comp
      (X := ⟨a x.label⟩) (Y := ⟨a y.label⟩) (Z := ⟨a z.label⟩)
      (evaluate a Δ g p) (g e)
    exact h.trans (congrArg
      (fun q => (eComp SSet.{max u w} (a x.label) (a y.label) (a z.label)).app Δ'
        ⟨q, (a y.label ⟶[SSet.{max u w}] a z.label).map θ (g e)⟩) ih)

variable (A : SimplicialComputad.{u, w} O)

/-- For a simplicial computad `A` and simplicially enriched category `C`, target objects and
values of every atomic arrow that commute with simplex operators via evaluation of their
prescribed path images. -/
@[ext]
structure Assignment where
  /-- The object of `C` assigned to each object label of the computad. -/
  obj : O → C
  /-- For each degree `Δ` and pair of labels `x,y`, the degree-`Δ` target Hom simplex assigned to
  every atomic arrow of `A` from `x` to `y`. -/
  atom (Δ : SimplexCategoryᵒᵖ) {x y : O} :
    A.generator Δ x y → (obj x ⟶[SSet.{max u w}] obj y).obj Δ
  /-- For a simplex operator `θ` and atomic arrow `g`, applying the target Hom operator to its
  assigned value equals evaluation of the path `A.operator θ g` with the target-degree atomic
  values. -/
  operator {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') {x y : O} (g : A.generator Δ x y) :
    (obj x ⟶[SSet.{max u w}] obj y).map θ (atom Δ g) =
      evaluate obj Δ' (atom Δ') (A.operator θ g)

/-- For a computad assignment `d`, simplex operator `θ : Δ ⟶ Δ′` and a degree-`Δ` path `p`,
applying the target Hom operator to its evaluation equals evaluation of `A.map θ p`. -/
theorem Assignment.map_natural (d : Assignment A (C := C))
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') {x y : O}
    (p : Path (A.generator Δ) x y) :
    (d.obj x ⟶[SSet.{max u w}] d.obj y).map θ (evaluate d.obj Δ (d.atom Δ) p) =
      evaluate d.obj Δ' (d.atom Δ') (A.map θ p) := by
  exact (evaluate_scalar d.obj θ (d.atom Δ) p).trans
    ((evaluate_congr d.obj Δ' _ _ (fun g => d.operator θ g) p).trans
      (evaluate_pathMap d.obj Δ' (d.atom Δ') (A.operator θ) p).symm)

/-- For a computad assignment `d` in a simplicially enriched category `C`, the enriched functor
from `A.Object` to `C` obtained by evaluating all atomic paths. -/
def Assignment.toFunctor (d : Assignment A (C := C)) : EnrichedFunctor SSet.{max u w}
  A.Object C where
  obj x := d.obj x.label
  map x y :=
    { app Δ := ↾evaluate d.obj Δ (d.atom Δ)
      naturality := by
        intro Δ Δ' θ
        ext p
        exact (d.map_natural A θ p).symm }
  map_id x := by
    ext Δ p
    rfl
  map_comp x y z := by
    ext Δ p
    exact evaluate_comp d.obj Δ (d.atom Δ) p.1 p.2

/-- For an enriched functor `F : A.Object ⟶ C` and a path `p` in degree `Δ`, its Hom image is the
evaluation of `p` with each atom assigned its image under `F`. -/
theorem functor_map_path (F : EnrichedFunctor SSet.{max u w} A.Object C)
    (Δ : SimplexCategoryᵒᵖ) {x y : O} (p : Path (A.generator Δ) x y) :
    (F.map ⟨x⟩ ⟨y⟩).app Δ p =
      evaluate (fun x => F.obj ⟨x⟩) Δ
        (fun {x y} g => (F.map ⟨x⟩ ⟨y⟩).app Δ (single g)) p := by
  suffices h : ∀ {x y : Vertex (A.generator Δ)} (p : Quiver.Path x y),
      (F.map ⟨x.label⟩ ⟨y.label⟩).app Δ p =
        evaluate (fun x => F.obj ⟨x⟩) Δ
          (fun {x y} g => (F.map ⟨x⟩ ⟨y⟩).app Δ (single g)) p from h p
  intro x y p
  induction p with
  | nil => exact congrArg (fun q => q.app Δ PUnit.unit) (F.map_id ⟨x.label⟩)
  | @cons y z p g ih =>
    rw [evaluate_cons]
    have h := congrArg (fun q => q.app Δ ⟨p, single g⟩)
      (F.map_comp ⟨x.label⟩ ⟨y.label⟩ ⟨z.label⟩)
    exact h.trans (congrArg
      (fun q => (eComp SSet.{max u w} (F.obj ⟨x.label⟩) (F.obj ⟨y.label⟩) (F.obj ⟨z.label⟩)).app Δ
        ⟨q, (F.map ⟨y.label⟩ ⟨z.label⟩).app Δ (single g)⟩) ih)

/-- For an enriched functor `F : A.Object ⟶ C`, the computad assignment obtained by its object
function and Hom images of singleton atomic paths. -/
def readback (F : EnrichedFunctor SSet.{max u w} A.Object C) : Assignment A (C := C) where
  obj x := F.obj ⟨x⟩
  atom Δ {x y} g := (F.map ⟨x⟩ ⟨y⟩).app Δ (single g)
  operator {Δ Δ'} θ {x y} g := by
    calc
      (F.obj ⟨x⟩ ⟶[SSet.{max u w}] F.obj ⟨y⟩).map θ ((F.map ⟨x⟩ ⟨y⟩).app Δ (single g)) =
          (F.map ⟨x⟩ ⟨y⟩).app Δ' (A.map θ (single g)) :=
        (NatTrans.naturality_apply (F.map ⟨x⟩ ⟨y⟩) θ (single g)).symm
      _ = (F.map ⟨x⟩ ⟨y⟩).app Δ' (A.operator θ g) :=
        congrArg ((F.map ⟨x⟩ ⟨y⟩).app Δ') (pathMap_single (A.operator θ) g)
      _ = evaluate (fun x => F.obj ⟨x⟩) Δ'
          (fun {x y} e => (F.map ⟨x⟩ ⟨y⟩).app Δ' (single e)) (A.operator θ g) :=
        functor_map_path A F Δ' (A.operator θ g)

/-- For an enriched functor `F : A.Object ⟶ C`, extending its atomic assignment returns `F`. -/
theorem toFunctor_readback (F : EnrichedFunctor SSet.{max u w} A.Object C) :
    (readback A F).toFunctor A = F := by
  refine EnrichedFunctor.ext SSet.{max u w} (F := (readback A F).toFunctor A) (G := F)
    (fun x => rfl) ?_
  intro x y
  ext Δ p
  exact (functor_map_path A F Δ p).symm

/-- For a computad assignment `d`, restricting its enriched extension to objects and atomic arrows
returns `d`. -/
theorem readback_toFunctor (d : Assignment A (C := C)) :
    readback A (d.toFunctor A) = d := by
  apply Assignment.ext
  · rfl
  · apply heq_of_eq
    funext Δ x y g
    exact evaluate_single d.obj Δ (d.atom Δ) g

/-- For a simplicial computad `A` and simplicially enriched category `C`, enriched functors
`A.Object ⟶ C` correspond bijectively to object and atomic-arrow assignments satisfying the
prescribed simplex-operator equations. -/
def functorEquiv : (EnrichedFunctor SSet.{max u w} A.Object C) ≃ Assignment A (C := C) where
  toFun := readback A
  invFun := Assignment.toFunctor A
  left_inv := toFunctor_readback A
  right_inv := readback_toFunctor A

end SSet.SimplicialComputad
