/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card

/-!
# Rectangle-DAGs for two-party search

Vertices carry rectangles of feasible inputs. At an internal vertex the children cover that
rectangle, and every sink gives a valid output on its rectangle. The same vertex may have
several parents. For Boolean outputs an unfolding gives a deterministic tree protocol.

## References

* A. Garg, M. Göös, P. Kamath and D. Sokolov, *Monotone Circuit Lower Bounds from Resolution*,
  Theory of Computing 16(13), 2020, §§2.1–2.2,
  <https://theoryofcomputing.org/articles/v016a013/v016a013.pdf#page=3>.
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- A rectangle in a two-party input space is specified by its two coordinate sets. -/
abbrev Rectangle (X Y : Type*) := Set X × Set Y

namespace Rectangle

variable {X Y : Type*}

/-- The pairs contained in a rectangle. -/
def points (R : Rectangle X Y) : Set (X × Y) := R.1 ×ˢ R.2

/-- If two rectangles cover a parent rectangle, one party can select a covering child using
only its own coordinate. A `false` bit selects `A` and a `true` bit selects `B`. -/
theorem exists_cover_choice {R A B : Rectangle X Y} (h : R.points ⊆ A.points ∪ B.points) :
    (∃ ask : X → Bool, ∀ x y, (x, y) ∈ R.points →
      (x, y) ∈ (if ask x then B else A).points) ∨
    (∃ ask : Y → Bool, ∀ x y, (x, y) ∈ R.points →
      (x, y) ∈ (if ask y then B else A).points) := by
  classical
  by_cases ha : R.1 ⊆ A.1
  · right
    refine ⟨fun y => decide (y ∉ A.2), ?_⟩
    intro x y hr
    by_cases hy : y ∈ A.2
    · simpa [hy] using (show (x, y) ∈ A.points from ⟨ha hr.1, hy⟩)
    · have hb : (x, y) ∈ B.points := (h hr).resolve_left (fun hA => hy hA.2)
      simpa [hy] using hb
  · by_cases hb : R.1 ⊆ B.1
    · right
      refine ⟨fun y => decide (y ∈ B.2), ?_⟩
      intro x y hr
      by_cases hy : y ∈ B.2
      · simpa [hy] using (show (x, y) ∈ B.points from ⟨hb hr.1, hy⟩)
      · have hA : (x, y) ∈ A.points := (h hr).resolve_right (fun hB => hy hB.2)
        simpa [hy] using hA
    · obtain ⟨z, hz, hn⟩ := Set.not_subset.mp hb
      have hY : R.2 ⊆ A.2 := fun y hy =>
        ((h (show (z, y) ∈ R.points from ⟨hz, hy⟩)).resolve_right (fun hB => hn hB.1)).2
      left
      refine ⟨fun x => decide (x ∉ A.1), ?_⟩
      intro x y hr
      by_cases hx : x ∈ A.1
      · simpa [hx] using (show (x, y) ∈ A.points from ⟨hx, hY hr.2⟩)
      · have hB : (x, y) ∈ B.points := (h hr).resolve_left (fun hA => hx hA.1)
        simpa [hx] using hB

end Rectangle

/-- A rectangle-DAG for a two-party search relation `S`. The root has no incoming edge
and admits every input. Internal rectangles are covered by their at most two children;
sinks announce an output satisfying `S` on the whole sink rectangle. -/
structure RectangleDAG (V X Y O : Type*) [Fintype V] (S : X → Y → O → Prop) where
  /-- The distinguished root vertex. -/
  root : V
  /-- The outgoing neighbors of each vertex. -/
  children : V → Finset V
  /-- There are no directed cycles, expressed by descent along outgoing edges. -/
  wf : WellFounded fun u v => u ∈ children v
  /-- The root has incoming degree zero. -/
  root_noIncoming : ∀ v, root ∉ children v
  /-- There are at most two distinct children. -/
  children_card_le : ∀ v, (children v).card ≤ 2
  /-- The rectangle at each vertex. -/
  label : V → Rectangle X Y
  /-- The root rectangle is the entire input space. -/
  root_full : (label root).points = Set.univ
  /-- On a non-sink vertex, each feasible input belongs to a child rectangle. -/
  cover : ∀ v, (children v).Nonempty → ∀ ⦃p⦄, p ∈ (label v).points →
    ∃ u ∈ children v, p ∈ (label u).points
  /-- The output label of a vertex with no children. -/
  output : (v : V) → children v = ∅ → O
  /-- Each sink output solves the search problem on that sink's rectangle. -/
  output_valid : ∀ v (hv : children v = ∅) ⦃x y⦄,
    (x, y) ∈ (label v).points → S x y (output v hv)

namespace RectangleDAG

variable {V X Y O : Type*} [Fintype V] {S : X → Y → O → Prop}

/-- The size counts each vertex once, even if it has multiple parents. -/
def size (_D : RectangleDAG V X Y O S) : ℕ := Fintype.card V

/-- A feasible input can reach a sink along outgoing edges, and its output is valid. -/
theorem exists_reachable_sink (D : RectangleDAG V X Y O S) {v : V} {x : X} {y : Y}
    (hxy : (x, y) ∈ (D.label v).points) :
    ∃ u, ∃ hu : D.children u = ∅,
      Relation.ReflTransGen (fun a b => b ∈ D.children a ∧ (x, y) ∈ (D.label b).points) v u ∧
        (x, y) ∈ (D.label u).points ∧ S x y (D.output u hu) := by
  induction v using D.wf.induction with
  | h v ih =>
    by_cases hv : D.children v = ∅
    · exact ⟨v, hv, .refl, hxy, D.output_valid v hv hxy⟩
    · obtain ⟨u, hu, hxy'⟩ := D.cover v (Finset.nonempty_iff_ne_empty.mpr hv) hxy
      obtain ⟨l, hl, hp, hxy'', hs⟩ := ih u hu hxy'
      exact ⟨l, hl, hp.head ⟨hu, hxy'⟩, hxy'', hs⟩

/-- The existence of a rectangle-DAG implies that the represented search problem is total. -/
theorem total (D : RectangleDAG V X Y O S) (x : X) (y : Y) : ∃ o, S x y o := by
  have h : (x, y) ∈ (D.label D.root).points := D.root_full.symm ▸ Set.mem_univ _
  obtain ⟨v, hv, _, _, hs⟩ := D.exists_reachable_sink h
  exact ⟨D.output v hv, hs⟩

/-- A Boolean-output rectangle-DAG can be unfolded into a deterministic binary tree
protocol, with no claim that the unfolding preserves its number of vertices. -/
theorem exists_protocol {T : X → Y → Bool → Prop} (D : RectangleDAG V X Y Bool T) :
    ∃ p : Protocol X Y, ∀ x y, T x y (p.eval x y) := by
  classical
  have go (v : V) : ∃ p : Protocol X Y, ∀ x y,
      (x, y) ∈ (D.label v).points → T x y (p.eval x y) := by
    induction v using D.wf.induction with
    | h v ih =>
      by_cases hv : D.children v = ∅
      · exact ⟨.output (D.output v hv), fun _ _ hxy => D.output_valid v hv hxy⟩
      have hn := Finset.nonempty_iff_ne_empty.mpr hv
      by_cases hc : (D.children v).card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        obtain ⟨p, hp⟩ := ih a (by simp [ha])
        refine ⟨p, fun x y hxy => hp x y ?_⟩
        obtain ⟨u, hu, hR⟩ := D.cover v hn hxy
        have : u = a := by simpa [ha] using hu
        simpa only [this] using hR
      have hc₂ : (D.children v).card = 2 := by
        have := hn.card_pos
        have := D.children_card_le v
        omega
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hc₂
      obtain ⟨pa, hpa⟩ := ih a (by simp [hs])
      obtain ⟨pb, hpb⟩ := ih b (by simp [hs])
      have hcov : (D.label v).points ⊆ (D.label a).points ∪ (D.label b).points := by
        intro x hx
        obtain ⟨u, hu, hR⟩ := D.cover v hn hx
        have ht : u = a ∨ u = b := by simpa [hs] using hu
        rcases ht with rfl | rfl
        · exact Or.inl hR
        · exact Or.inr hR
      rcases Rectangle.exists_cover_choice hcov with ⟨ask, h⟩ | ⟨ask, h⟩
      · refine ⟨.alice ask pa pb, fun x y hxy => ?_⟩
        have hm := h x y hxy
        cases hbit : ask x <;> simp [hbit] at hm
        · simpa [Protocol.eval, hbit] using hpa x y hm
        · simpa [Protocol.eval, hbit] using hpb x y hm
      · refine ⟨.bob ask pa pb, fun x y hxy => ?_⟩
        have hm := h x y hxy
        cases hbit : ask y <;> simp [hbit] at hm
        · simpa [Protocol.eval, hbit] using hpa x y hm
        · simpa [Protocol.eval, hbit] using hpb x y hm
  obtain ⟨p, hp⟩ := go D.root
  exact ⟨p, fun x y => hp x y (D.root_full.symm ▸ Set.mem_univ _)⟩

end RectangleDAG
end MathlibExt.Computability.CommunicationComplexity
