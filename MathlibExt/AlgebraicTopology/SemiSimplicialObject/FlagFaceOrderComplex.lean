/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.IncidenceFlagSubdivision
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Sort

/-! # The face-order complex of a semisimplicial set -/

@[expose]
public noncomputable section

open CategoryTheory Opposite Function
open scoped Simplicial

universe u

namespace SemiSimplicialSubdivision

variable {X : SemiSimplicialObject (Type u)}

def Below (a b : X.Elementsᵒᵖ) : Prop := Nonempty (a ⟶ b)

lemma below_refl (a : X.Elementsᵒᵖ) : Below a a := ⟨𝟙 _⟩

lemma below_trans {a b c : X.Elementsᵒᵖ} : Below a b → Below b c → Below a c :=
  fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩

@[instance_reducible]
def faceOrder (X : SemiSimplicialObject (Type u)) : PartialOrder X.Elementsᵒᵖ where
  le := Below
  le_refl := below_refl
  le_trans _ _ _ := below_trans
  le_antisymm _ _ := fun ⟨f⟩ ⟨g⟩ ↦ eq_of_dim f (le_antisymm (dim_le f) (dim_le g))

def orderComplex (X : SemiSimplicialObject (Type u)) : AbstractSimplicialComplex X.Elementsᵒᵖ where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Below a b ∨ Below b a}
  isRelLowerSet_faces := fun {_} h ↦ ⟨h.1, fun _ ht hn ↦
    ⟨hn, fun a ha b hb ↦ h.2 a (ht ha) b (ht hb)⟩⟩
  singleton_mem a := by simp [below_refl]

lemma face_iff (s : Finset X.Elementsᵒᵖ) : s ∈ orderComplex X ↔
    s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, Below a b ∨ Below b a := Iff.rfl

private lemma rank_inj {s : Finset X.Elementsᵒᵖ} (hs : s ∈ orderComplex X) :
    Set.InjOn dim (s : Set X.Elementsᵒᵖ) := by
  intro a ha b hb h
  rcases ((face_iff s).mp hs).2 a ha b hb with hab | hba
  · exact eq_of_dim hab.some h
  · exact (eq_of_dim hba.some h.symm).symm

-- Ordered coordinates for an abstract face, sorted by the original simplex dimension.
open Classical in
structure OrderedFace (X : SemiSimplicialObject (Type u)) (k : ℕ) where
  point : Fin (k + 1) → X.Elementsᵒᵖ
  strict : StrictMono fun i ↦ dim (point i)
  face : Finset.univ.image point ∈ orderComplex X

namespace OrderedFace

@[ext] lemma ext {k : ℕ} {p q : OrderedFace X k} (h : ∀ i, p.point i = q.point i) : p = q := by
  cases p; cases q; congr; exact funext h

open Classical in
def support {k : ℕ} (p : OrderedFace X k) : Finset X.Elementsᵒᵖ := Finset.univ.image p.point

lemma mem_support {k : ℕ} (p : OrderedFace X k) {a : X.Elementsᵒᵖ} :
    a ∈ p.support ↔ ∃ i, p.point i = a := by classical simp [support]

lemma support_card {k : ℕ} (p : OrderedFace X k) : p.support.card = k + 1 := by
  classical
  rw [support, Finset.card_image_of_injective _ (fun i j h ↦ p.strict.injective (congrArg dim h))]
  simp

lemma rank_ordered {k : ℕ} (p : OrderedFace X k) :
    (fun i ↦ dim (p.point i)) = (p.support.image dim).orderEmbOfFin
      (by rw [Finset.card_image_of_injOn (rank_inj (s := p.support) p.face), support_card]) := by
  apply Finset.orderEmbOfFin_unique _ _ p.strict
  intro i; exact Finset.mem_image.mpr ⟨_, p.mem_support.mpr ⟨i, rfl⟩, rfl⟩

lemma support_injective {k : ℕ} : Injective (support (X := X) (k := k)) := by
  intro p q h
  have e : (fun i ↦ dim (p.point i)) = fun i ↦ dim (q.point i) := by
    rw [p.rank_ordered, q.rank_ordered]; congr!
  ext i
  exact rank_inj (s := p.support) p.face (p.mem_support.mpr ⟨i, rfl⟩)
    (by change q.point i ∈ p.support; rw [h]; exact q.mem_support.mpr ⟨i, rfl⟩) (congrFun e i)

open Classical in
private def enumerate (s : Finset X.Elementsᵒᵖ) (hs : s ∈ orderComplex X) {k : ℕ}
    (hc : s.card = k + 1) : OrderedFace X k := by
  letI : LinearOrder s := LinearOrder.lift' (fun a : s ↦ dim a.val)
    (fun a b h ↦ Subtype.ext (rank_inj hs a.property b.property h))
  let e := Fintype.orderIsoFinOfCardEq s (by simpa using hc)
  refine ⟨fun i ↦ (e i).val, e.strictMono, ?_⟩
  have he : Finset.univ.image (fun i ↦ (e i).val) = s := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro h; exact ⟨e.symm ⟨a,h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  rwa [he]

lemma support_onto {k : ℕ} (s : Finset X.Elementsᵒᵖ) (hs : s ∈ orderComplex X)
    (hc : s.card = k + 1) : ∃ p : OrderedFace X k, p.support = s := by
  refine ⟨enumerate s hs hc, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro a h; obtain ⟨i, rfl⟩ := (mem_support _).mp h
    unfold enumerate; apply Subtype.property
  · rw [support_card, hc]

/-- **An ordered face is uniquely determined by its finite chain of simplex labels.**

In the face-order complex of a delta complex, a face of cardinality $k+1$ has exactly
one enumeration in increasing dimension. Passing to the unordered support is a bijection
from these ordered faces to the actual finite faces of that cardinality.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133. -/
def supportEquiv (X : SemiSimplicialObject (Type u)) (k : ℕ) : OrderedFace X k ≃
    {s : Finset X.Elementsᵒᵖ // s ∈ orderComplex X ∧ s.card = k + 1} :=
  Equiv.ofBijective (fun p ↦ ⟨p.support, p.face, p.support_card⟩)
    ⟨fun _ _ h ↦ support_injective (congrArg Subtype.val h), fun ⟨s,hs,hc⟩ ↦ by
      obtain ⟨p, h⟩ := support_onto s hs hc; exact ⟨p, Subtype.ext h⟩⟩

def restrict {k l : ℕ} (p : OrderedFace X l) (e : Fin (k + 1) ↪o Fin (l + 1)) :
    OrderedFace X k where
  point i := p.point (e i)
  strict := p.strict.comp e.strictMono
  face := by
    classical
    apply ((orderComplex X).isRelLowerSet_faces p.face).2
    · intro a h; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact p.mem_support.mpr ⟨e i, rfl⟩
    · exact Finset.univ_nonempty.image _

end OrderedFace

def faceDiagram (X : SemiSimplicialObject (Type u)) : SemiSimplicialObject (Type u) where
  obj a := OrderedFace X a.unop.len
  map f := ↾fun p ↦ p.restrict (SemiSimplexCategory.homEquiv f.unop)
  map_id a := by apply ConcreteCategory.hom_ext; intro x; ext; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro x; apply OrderedFace.ext; intro i
    change x.point (SemiSimplexCategory.homEquiv (f ≫ g).unop i) = _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; rfl

end SemiSimplicialSubdivision
