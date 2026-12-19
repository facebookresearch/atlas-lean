/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.FlagFaceOrderComplex

/-! # Two subdivisions of a delta complex -/

@[expose]
public noncomputable section

open CategoryTheory Opposite Function
open scoped Simplicial

universe u

namespace SemiSimplicialSubdivision

variable {X : SemiSimplicialObject (Type u)}

namespace Flag

open Classical in
def asFace {k : ℕ} (p : Flag X k) : OrderedFace X k where
  point := p.chain.obj
  strict := p.increasing
  face := by
    refine ⟨Finset.univ_nonempty.image _, ?_⟩
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rcases le_total i j with h | h
    · exact Or.inl ⟨p.chain.map (homOfLE h)⟩
    · exact Or.inr ⟨p.chain.map (homOfLE h)⟩

open Classical in
lemma support_restrict {k l : ℕ} (p : Flag X l) (e : Fin (k + 1) ↪o Fin (l + 1)) :
    (p.restrict e).asFace.support = Finset.univ.image (fun i ↦ p.chain.obj (e i)) := rfl

end Flag

namespace OrderedFace

lemma below_of_le {k : ℕ} (p : OrderedFace X k) {i j : Fin (k + 1)} (h : i ≤ j) :
    Below (p.point i) (p.point j) := by
  obtain rfl | h := eq_or_lt_of_le h
  · exact below_refl _
  have hface := (face_iff p.support).mp p.face
  rcases hface.2 _ (p.mem_support.mpr ⟨i, rfl⟩) _ (p.mem_support.mpr ⟨j, rfl⟩) with a | b
  · exact a
  · exact ((p.strict h).not_ge (dim_le b.some)).elim

def asFlag {k : ℕ} (p : OrderedFace X k) (h : DistinctVertices X) : Flag X k where
  chain := {
    obj := p.point
    map := fun f ↦ (p.below_of_le (leOfHom f)).some
    map_id := fun _ ↦ incidence_unique h _ _
    map_comp := fun _ _ ↦ incidence_unique h _ _ }
  increasing := p.strict

end OrderedFace

def flagEquiv (h : DistinctVertices X) (k : ℕ) : Flag X k ≃ OrderedFace X k where
  toFun := Flag.asFace
  invFun p := p.asFlag h
  left_inv p := by
    apply Flag.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ incidence_unique h _ _)
  right_inv p := OrderedFace.ext (fun _ ↦ rfl)

/-- **Subdividing a delta complex with distinct simplex vertices gives its face-order complex.**

For a delta complex with distinct vertices in each simplex, assigning to each incidence
flag its underlying chain of faces gives an isomorphism of semisimplicial sets.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133, for the subdivision result. The identification with the
ordered face diagram is derived here. -/
def subdivisionIso (h : DistinctVertices X) : subdivision X ≅ faceDiagram X :=
  NatIso.ofComponents (fun a ↦ (flagEquiv h a.unop.len).toIso) (by
    intro a b f; apply ConcreteCategory.hom_ext; intro x; apply OrderedFace.ext; intro i; rfl)

def secondSubdivisionIso (X : SemiSimplicialObject (Type u)) :
    subdivision (subdivision X) ≅ faceDiagram (subdivision X) :=
  subdivisionIso (subdivision_vertices X)

/-- **The second barycentric subdivision is an abstract simplicial complex.**

For an arbitrary delta complex, sending each $k$-simplex of its second subdivision, a flag
of $k+1$ simplices of the first subdivision, to the set of these simplices is a bijection
onto the $(k+1)$-element faces of the face-order complex of the first subdivision. These
simplices are the barycenters at its vertices. The faces of the face-order complex are the
finite nonempty sets of simplices of the first subdivision in which any two are comparable
under the face relation.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 23, printed p. 133, for the two-step conclusion. The bijection with marked
face supports of each cardinality is derived here. -/
def secondFaces (X : SemiSimplicialObject (Type u)) (k : ℕ) :
    (subdivision (subdivision X)) _⦋k⦌ₛ ≃
      {s : Finset (subdivision X).Elementsᵒᵖ // s ∈ orderComplex (subdivision X) ∧
        s.card = k + 1} :=
  (flagEquiv (subdivision_vertices X) k).trans (OrderedFace.supportEquiv (subdivision X) k)

open Classical in
lemma secondFaces_apply {k : ℕ} (p : Flag (subdivision X) k) :
    (secondFaces X k p).val = Finset.univ.image p.chain.obj := rfl

open Classical in
lemma secondFaces_restrict {k l : ℕ} (p : Flag (subdivision X) l)
    (e : Fin (k + 1) ↪o Fin (l + 1)) :
    (secondFaces X k (p.restrict e)).val = Finset.univ.image (fun i ↦ p.chain.obj (e i)) := rfl

end SemiSimplicialSubdivision
