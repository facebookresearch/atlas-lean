/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic

/-! # Barycentric subdivision by flags of face incidences -/

@[expose] public noncomputable section

open CategoryTheory Opposite Function
open scoped Simplicial

universe u

namespace SemiSimplicialSubdivision

variable {X : SemiSimplicialObject (Type u)}

-- The category of elements points from simplex to face; its opposite retains the actual
-- embeddings from face to simplex, even when two embeddings have the same two endpoints.
def dim (a : X.Elementsᵒᵖ) : ℕ := a.unop.obj.unop.len

lemma dim_le {a b : X.Elementsᵒᵖ} (f : a ⟶ b) : dim a ≤ dim b := by
  have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f.unop.hom.unop).injective
  simpa [dim] using h

lemma eq_of_dim {a b : X.Elementsᵒᵖ} (f : a ⟶ b) (h : dim a = dim b) : a = b := by
  apply Opposite.unop_injective
  have e : b.unop.obj = a.unop.obj := Opposite.unop_injective (SemiSimplexCategory.ext h.symm)
  apply Functor.Elements.ext _ _ e.symm
  have only (c : SemiSimplexCategory) (g : c ⟶ c) : g = 𝟙 c := by
    apply SemiSimplexCategory.hom_ext
    apply RelEmbedding.ext
    exact congrFun (SemiSimplexCategory.homEquiv g).strictMono.eq_id
  have uniq {c d : SemiSimplexCategoryᵒᵖ} (g : c ⟶ d) (he : c = d) : g = eqToHom he := by
    subst d
    apply Quiver.Hom.unop_inj
    exact only _ _
  have hf := uniq f.unop.hom e
  have hh := f.unop.map_val
  rw [hf] at hh
  rw [← hh, ← ConcreteCategory.comp_apply, ← X.map_comp]
  simp

structure Flag (X : SemiSimplicialObject (Type u)) (k : ℕ) where
  chain : Fin (k + 1) ⥤ X.Elementsᵒᵖ
  increasing : StrictMono fun i ↦ dim (chain.obj i)

namespace Flag

@[ext] lemma ext {k : ℕ} {a b : Flag X k} (h : a.chain = b.chain) : a = b := by
  cases a; cases b; congr

def restrict {k l : ℕ} (a : Flag X l) (e : Fin (k + 1) ↪o Fin (l + 1)) : Flag X k where
  chain := e.monotone.functor ⋙ a.chain
  increasing := a.increasing.comp e.strictMono

lemma obj_restrict {k l : ℕ} (a : Flag X l) (e : Fin (k + 1) ↪o Fin (l + 1)) (i : Fin (k + 1)) :
    (a.restrict e).chain.obj i = a.chain.obj (e i) := rfl

end Flag

def subdivision (X : SemiSimplicialObject (Type u)) : SemiSimplicialObject (Type u) where
  obj a := Flag X a.unop.len
  map f := ↾fun a ↦ a.restrict (SemiSimplexCategory.homEquiv f.unop)
  map_id a := by apply ConcreteCategory.hom_ext; intro x; apply Flag.ext; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro x; apply Flag.ext
    change (x.restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop)).chain = _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]
    rfl

def select {a : SemiSimplexCategory} (i : Fin (a.len + 1)) : ⦋0⦌ₛ ⟶ a :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ i)
    (by intro x y h; exact (h.ne (Subsingleton.elim (α := Fin 1) x y)).elim))

def vertex {a : SemiSimplexCategory} (x : X.obj (op a)) (i : Fin (a.len + 1)) : X _⦋0⦌ₛ :=
  X.map (select i).op x

lemma vertex_map {a b : SemiSimplexCategory} (f : a ⟶ b) (x : X.obj (op b)) (i : Fin (a.len + 1)) :
    vertex (X.map f.op x) i = vertex x (SemiSimplexCategory.homEquiv f i) := by
  unfold vertex
  rw [← ConcreteCategory.comp_apply, ← X.map_comp]
  have eq : select i ≫ f = select (SemiSimplexCategory.homEquiv f i) := by
    apply SemiSimplexCategory.hom_ext
    rw [SemiSimplexCategory.homEquiv_comp]; rfl
  rw [← eq]; rfl

def DistinctVertices (X : SemiSimplicialObject (Type u)) : Prop :=
  ∀ (a : SemiSimplexCategory) (x : X.obj (op a)), Injective (vertex x)

/-- **Every simplex in the first barycentric subdivision has distinct vertices.**

A simplex is a flag of proper face incidences, not merely a list of face labels. Its vertices
are the barycenters of the successive original simplices. Their dimensions increase strictly,
so selecting different positions gives different vertices even when original vertices coincide.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133. -/
lemma subdivision_vertices (X : SemiSimplicialObject (Type u)) :
    DistinctVertices (subdivision X) := by
  intro a x i j h
  exact x.increasing.injective (congrArg (fun z : Flag X 0 ↦ dim (z.chain.obj 0)) h)

/-- **Distinct vertices determine each face inclusion between two fixed simplices.**

Suppose no simplex of a delta complex has a repeated vertex. Between a specified face and
a specified simplex there is at most one incidence: the images of its ordered vertices
uniquely determine the order-preserving injection.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133. -/
lemma incidence_unique (h : DistinctVertices X) {a b : X.Elementsᵒᵖ} (f g : a ⟶ b) : f = g := by
  apply Quiver.Hom.unop_inj
  apply Functor.Elements.hom_ext
  apply Quiver.Hom.unop_inj
  apply SemiSimplexCategory.hom_ext
  apply RelEmbedding.ext
  intro i
  apply h _ b.unop.val
  have hf := vertex_map f.unop.hom.unop b.unop.val i
  have hg := vertex_map g.unop.hom.unop b.unop.val i
  rw [← hf, ← hg]
  exact congrArg (fun t ↦ vertex t i) (f.unop.map_val.trans g.unop.map_val.symm)

-- The zero-flags are precisely barycenters of the old simplices, in every dimension.
def barycenterEquiv (X : SemiSimplicialObject (Type u)) :
    (subdivision X) _⦋0⦌ₛ ≃ X.Elementsᵒᵖ where
  toFun p := p.chain.obj 0
  invFun a := ⟨(Functor.const (Fin 1)).obj a,
    fun i j h ↦ (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim⟩
  left_inv p := by
    apply Flag.ext
    refine CategoryTheory.Functor.ext (F := (Functor.const (Fin 1)).obj (p.chain.obj 0))
      (G := p.chain) (fun i ↦ congrArg p.chain.obj (Subsingleton.elim (α := Fin 1) 0 i)) ?_
    intro i j f
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    have ef : f = 𝟙 _ := Subsingleton.elim _ _
    simp [ef]
  right_inv _ := rfl

lemma selected_barycenter {k : ℕ} (p : Flag X k) (i : Fin (k + 1)) :
    barycenterEquiv X (vertex (X := subdivision X) (a := ⦋k⦌ₛ) p i) = p.chain.obj i := rfl

namespace Flag

-- The parent simplex is the terminal object of the flag. The arrow into it remembers the
-- actual face occurrence, not just the name of the face downstairs.
def intoParent {k : ℕ} (p : Flag X k) (i : Fin (k + 1)) :
    (p.chain.obj i).unop.obj.unop ⟶ (p.chain.obj (Fin.last k)).unop.obj.unop :=
  (p.chain.map (homOfLE (Fin.le_last i))).unop.hom.unop

lemma parent_restrict {k : ℕ} (p : Flag X k) (i : Fin (k + 1)) :
    X.map (p.intoParent i).op (p.chain.obj (Fin.last k)).unop.val = (p.chain.obj i).unop.val :=
  (p.chain.map (homOfLE (Fin.le_last i))).unop.map_val

def parentSupport {k : ℕ} (p : Flag X k) (i : Fin (k + 1)) :
    Finset (Fin (dim (p.chain.obj (Fin.last k)) + 1)) :=
  Finset.univ.map (SemiSimplexCategory.homEquiv (p.intoParent i)).toEmbedding

lemma parentSupport_card {k : ℕ} (p : Flag X k) (i : Fin (k + 1)) :
    (p.parentSupport i).card = dim (p.chain.obj i) + 1 := by simp [parentSupport, dim]

/-- **The marked faces in a barycentric flag are strictly nested in the parent.**

Map each member of the flag to the final simplex by its composite incidence. The sets of
parent vertex positions hit by these injections increase strictly along the flag. These
are positions in the parent ordinal, before any identifications of geometric vertices.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133. -/
lemma parentSupport_nested {k : ℕ} (p : Flag X k) : StrictMono p.parentSupport := by
  intro i j hij
  have comp : (p.chain.map (homOfLE hij.le)).unop.hom.unop ≫ p.intoParent j = p.intoParent i := by
    have h := p.chain.map_comp (homOfLE hij.le) (homOfLE (Fin.le_last j))
    exact congrArg (fun f ↦ f.unop.hom.unop) h.symm
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, fun e ↦ (p.increasing hij).ne (by
    have h := congrArg Finset.card e; simp only [parentSupport_card, Nat.add_right_cancel_iff] at h
    exact h)⟩
  intro a ha; obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp ha
  apply Finset.mem_map.mpr
  refine ⟨SemiSimplexCategory.homEquiv (p.chain.map (homOfLE hij.le)).unop.hom.unop m,
    Finset.mem_univ _, ?_⟩
  have h := congrArg (fun f ↦ SemiSimplexCategory.homEquiv f m) comp
  simp only [SemiSimplexCategory.homEquiv_comp] at h
  exact h

lemma parentSupport_last {k : ℕ} (p : Flag X k) : p.parentSupport (Fin.last k) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [p.parentSupport_card, Fintype.card_fin]

def shape {k : ℕ} (p : Flag X k) : Fin (k + 1) ⥤ SemiSimplexCategory :=
  p.chain ⋙ (Functor.Elements.π X).leftOp

-- Given a nested sequence of ordinal faces in one parent, obtain its flag by pulling the
-- parent label back along the face inclusions. Composition supplies the incidence laws.
def fromParent {k : ℕ} (F : Fin (k + 1) ⥤ SemiSimplexCategory)
    (h : StrictMono fun i ↦ (F.obj i).len) (x : X.obj (op (F.obj (Fin.last k)))) : Flag X k where
  chain := {
    obj := fun i ↦ op (X.elementsMk (op (F.obj i)) (X.map (F.map (homOfLE (Fin.le_last i))).op x))
    map := fun {i j} f ↦ (Functor.Elements.homMk (F.map f).op (by
      rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, ← F.map_comp]; rfl)).op
    map_id := fun _ ↦ by apply Quiver.Hom.unop_inj; apply Functor.Elements.hom_ext; simp
    map_comp := fun f g ↦ by apply Quiver.Hom.unop_inj; apply Functor.Elements.hom_ext; simp }
  increasing := h

lemma fromParent_shape {k : ℕ} (F : Fin (k + 1) ⥤ SemiSimplexCategory)
    (h : StrictMono fun i ↦ (F.obj i).len) (x : X.obj (op (F.obj (Fin.last k)))) :
    (fromParent F h x).shape = F := rfl

lemma rebuild {k : ℕ} (p : Flag X k) :
    fromParent p.shape p.increasing (p.chain.obj (Fin.last k)).unop.val = p := by
  let q := fromParent p.shape p.increasing (p.chain.obj (Fin.last k)).unop.val
  have e (i : Fin (k + 1)) : q.chain.obj i = p.chain.obj i := by
    apply Opposite.unop_injective
    refine Functor.Elements.ext (q.chain.obj i).unop (p.chain.obj i).unop rfl ?_
    change X.map (𝟙 _) (X.map (p.intoParent i).op _) = _
    simpa using p.parent_restrict i
  apply Flag.ext
  refine CategoryTheory.Functor.ext (F := q.chain) (G := p.chain) e ?_
  intro i j f
  apply (Functor.Elements.π X).leftOp.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change (p.chain.map f).unop.hom.unop =
    𝟙 _ ≫ (p.chain.map f).unop.hom.unop ≫ 𝟙 _
  simp

end Flag

end SemiSimplicialSubdivision
