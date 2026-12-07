/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Structural balance of complete signed graphs

A Boolean edge label records whether the edge is negative: `false` is positive and `true`
is negative. The two classes of a vertex assignment are its Boolean fibers; either may be empty.

Harary, *On the notion of balance of a signed graph*, Theorem 1, pp. 143–144,
uses triangles through a fixed vertex in the proof of his all-cycle balance theorem.
Here we prove the triangle formulation of Easley and Kleinberg, *Networks, Crowds, and
Markets*, §5.2. The pivot argument does not need finiteness. We also include the empty vertex type:
there are no triangles or edges, and both classes are empty.
-/

@[expose] public section

namespace SimpleGraph.EdgeLabeling

/-- A signing `σ` of a simple graph `G` is triangle-balanced when every triangle in `G` has zero or
two edges labeled `true` (negative) by `σ`. -/
def IsTriangleBalanced {V : Type*} {G : SimpleGraph V} (σ : EdgeLabeling G Bool) : Prop :=
  ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z),
    ((σ.get x y hxy ^^ σ.get x z hxz) ^^ σ.get y z hyz) = false

/-- A signing `σ` of a simple graph `G` is induced by `side : V → Bool` when `σ` labels each edge
of `G` according to its endpoints: `true` (negative) if their `side` values differ, `false`
(positive) if they agree. -/
def IsInducedBy {V : Type*} {G : SimpleGraph V} (σ : EdgeLabeling G Bool) (side : V → Bool) :
    Prop := ∀ ⦃x y : V⦄ (h : G.Adj x y), σ.get x y h = (side x ^^ side y)

/-- On any simple graph `G`, if a signing `σ` makes an edge negative exactly when its endpoints
have different values under `side : V → Bool`, then every triangle in `G` has zero or two negative
edges. -/
theorem IsInducedBy.isTriangleBalanced {V : Type*} {G : SimpleGraph V}
    {σ : EdgeLabeling G Bool} {side : V → Bool} (h : σ.IsInducedBy side) :
    σ.IsTriangleBalanced := by
  intro x y z hxy hxz hyz
  rw [h hxy, h hxz, h hyz]
  cases side x <;> cases side y <;> cases side z <;> rfl

end SimpleGraph.EdgeLabeling

namespace SimpleGraph.TopEdgeLabeling

/-- For a signing `σ` of the complete graph on `V` with decidable vertex equality, `σ.pivotSide p x`
is `false` if `x = p`. Otherwise it is the label on the edge from `p` to `x`: `false` for a positive
edge and `true` for a negative edge. -/
def pivotSide {V : Type*} [DecidableEq V] (σ : TopEdgeLabeling V Bool) (p x : V) : Bool :=
  if h : p = x then false else σ.get p x h

/-- Let `σ` be a signing of the complete graph on `V` with decidable vertex equality. If every
triangle has zero or two negative edges, then for any pivot `p`, an edge is negative exactly when
its endpoints have different values under `σ.pivotSide p`. This assignment puts `p` and its positive
neighbors on one side and its negative neighbors on the other. -/
theorem isInducedBy_pivotSide {V : Type*} [DecidableEq V] {σ : TopEdgeLabeling V Bool}
    (h : σ.IsTriangleBalanced) (p : V) : σ.IsInducedBy (σ.pivotSide p) := by
  intro x y hxy
  change x ≠ y at hxy
  by_cases hpx : p = x
  · subst x
    simp [pivotSide, hxy]
  by_cases hpy : p = y
  · subst y
    simpa [pivotSide, hpx] using (EdgeLabeling.get_comm (C := σ) p x hxy)
  simp only [pivotSide, dite_eq_right hpx, dite_eq_right hpy]
  exact (bne_eq_false_iff_eq.mp (h hpx hpy hxy)).symm

/-- **Structural balance theorem.** For a signing `σ` of the complete graph on any vertex type `V`,
every triangle has zero or two negative edges if and only if some assignment `side : V → Bool`
makes an edge negative (labeled `true`) exactly when its endpoints have different `side` values.
Either Boolean class may be empty; both are empty when `V` is empty. -/
theorem isTriangleBalanced_iff_exists_isInducedBy {V : Type*} (σ : TopEdgeLabeling V Bool) :
    σ.IsTriangleBalanced ↔ ∃ side : V → Bool, σ.IsInducedBy side := by
  classical
  refine ⟨?_, fun ⟨_, h⟩ ↦ h.isTriangleBalanced⟩
  intro h
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ ↦ false, fun ⦃x _⦄ _ ↦ hV.elim' x⟩
  · obtain ⟨p⟩ := hV
    exact ⟨σ.pivotSide p, isInducedBy_pivotSide h p⟩

end SimpleGraph.TopEdgeLabeling
