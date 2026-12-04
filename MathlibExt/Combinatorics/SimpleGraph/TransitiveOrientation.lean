/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import Mathlib.Algebra.Order.Group.End

/-!
# Transitive orientations of simple graphs

A transitive orientation of a graph and a transitive orientation of its complement together
give a strict total order on the vertices. In a finite graph, an automorphism that preserves
both orientations fixes every vertex.

The proof is promoted from this repository's FormalizedPapers formalization of Pavel Klavík
and Peter Zeman, *Automorphism Groups of Comparability Graphs*, Lemma 4.1 (arXiv:1506.05064v1),
in `FormalizedPapers.Combinatorics.KlavikZeman2015.OrientationPairs.Main`.
-/

namespace SimpleGraph

/-- A transitive orientation of `G` is an orientation of its edges whose relation is transitive. -/
@[expose] public def IsTransitiveOrientation {V : Type*} (G : SimpleGraph V)
    (r : V → V → Prop) : Prop :=
  G.IsOrientation r ∧ IsTrans V r

/-- A transitive orientation is a transitive relation whose symmetrization is adjacency.
Opposite arcs would force a loop by transitivity. -/
public theorem isTransitiveOrientation_iff {V : Type*} (G : SimpleGraph V) (r : V → V → Prop) :
    G.IsTransitiveOrientation r ↔
      (∀ x y, G.Adj x y ↔ r x y ∨ r y x) ∧ ∀ ⦃x y z⦄, r x y → r y z → r x z := by
  constructor
  · rintro ⟨⟨hsupp, hxor⟩, ⟨htrans⟩⟩
    refine ⟨fun x y => ⟨fun hadj => ?_, ?_⟩, fun x y z => htrans x y z⟩
    · rcases hxor x y hadj with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (h | h)
      · exact hsupp x y h
      · exact (hsupp y x h).symm
  · rintro ⟨hcover, htrans⟩
    refine ⟨⟨fun x y h => (hcover x y).2 (Or.inl h), fun x y hadj => ?_⟩, ⟨@htrans⟩⟩
    rcases (hcover x y).1 hadj with h | h
    · exact Or.inl ⟨h, fun h' => G.loopless.irrefl x ((hcover x x).2 (Or.inl (htrans h h')))⟩
    · exact Or.inr ⟨h, fun h' => G.loopless.irrefl y ((hcover y y).2 (Or.inl (htrans h h')))⟩

private theorem isStrictTotalOrder_or {V : Type*} {G : SimpleGraph V} {r s : V → V → Prop}
    (hr : G.IsTransitiveOrientation r) (hs : Gᶜ.IsTransitiveOrientation s) :
    IsStrictTotalOrder V (fun x y => r x y ∨ s x y) := by
  classical
  have hr' := (isTransitiveOrientation_iff G r).1 hr
  have hs' := (isTransitiveOrientation_iff Gᶜ s).1 hs
  have hedge {x y : V} (h : r x y) : G.Adj x y := (hr'.1 x y).2 (Or.inl h)
  have hnonedge {x y : V} (h : s x y) : ¬ G.Adj x y :=
    (G.compl_adj x y).1 ((hs'.1 x y).2 (Or.inl h)) |>.2
  have htotal (x y : V) (hne : x ≠ y) : (r x y ∨ s x y) ∨ (r y x ∨ s y x) := by
    by_cases h : G.Adj x y
    · exact ((hr'.1 x y).1 h).imp Or.inl Or.inl
    · exact ((hs'.1 x y).1 ((G.compl_adj x y).2 ⟨hne, h⟩)).imp Or.inr Or.inr
  refine
    { irrefl := fun x h => h.elim (fun h => G.loopless.irrefl x (hedge h))
        (fun h => Gᶜ.loopless.irrefl x ((hs'.1 x x).2 (Or.inl h)))
      trichotomous := fun x y hxy hyx => by
        by_contra hne
        exact (htotal x y hne).elim hxy hyx
      trans := ?_ }
  -- In the mixed cases, a reverse arc would put an edge in both graphs.
  intro x y z hxy hyz
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
  · exact Or.inl (hr'.2 hxy hyz)
  · have hne : x ≠ z := fun h => hnonedge hyz (h ▸ (hedge hxy).symm)
    refine (htotal x z hne).resolve_right ?_
    rintro (hzx | hzx)
    · exact hnonedge hyz (hedge (hr'.2 hzx hxy)).symm
    · exact hnonedge (hs'.2 hyz hzx) (hedge hxy).symm
  · have hne : x ≠ z := fun h => hnonedge hxy (h.symm ▸ (hedge hyz).symm)
    refine (htotal x z hne).resolve_right ?_
    rintro (hzx | hzx)
    · exact hnonedge hxy (hedge (hr'.2 hyz hzx)).symm
    · exact hnonedge (hs'.2 hzx hxy) (hedge hyz).symm
  · exact Or.inr (hs'.2 hxy hyz)

/-- An automorphism of a finite graph is the identity if it preserves a transitive orientation
of the graph and a transitive orientation of its complement. -/
public theorem Iso.eq_one_of_preserves_transitive_orientations {V : Type*} [Finite V]
    {G : SimpleGraph V} (σ : G ≃g G) {r s : V → V → Prop}
    (hr : G.IsTransitiveOrientation r) (hs : Gᶜ.IsTransitiveOrientation s)
    (hσr : ∀ x y, r (σ x) (σ y) ↔ r x y) (hσs : ∀ x y, s (σ x) (σ y) ↔ s x y) :
    σ = 1 := by
  classical
  let t : V → V → Prop := fun x y => r x y ∨ s x y
  let : IsStrictTotalOrder V t := isStrictTotalOrder_or hr hs
  let : LinearOrder V := linearOrderOfSTO t
  have hmono : StrictMono (σ : V → V) := by
    intro x y h
    exact Or.imp (hσr x y).2 (hσs x y).2 h
  ext x
  exact hmono.apply_eq

end SimpleGraph
