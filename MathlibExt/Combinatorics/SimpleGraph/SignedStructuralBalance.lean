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
is negative. The two classes of a vertex assignment are its Boolean fibers; one may be empty.

Harary, *On the notion of balance of a signed graph*, Theorem 1, pp. 143–144,
uses triangles through a fixed vertex in the proof of his all-cycle balance theorem.
Here we prove the triangle formulation of Easley and Kleinberg, *Networks, Crowds, and
Markets*, §5.2. The pivot argument does not need finiteness.
-/

@[expose] public section

namespace SimpleGraph.EdgeLabeling

/-- Every triangle has an even number of negative edges (zero or two). -/
def IsTriangleBalanced {V : Type*} {G : SimpleGraph V} (σ : EdgeLabeling G Bool) : Prop :=
  ∀ ⦃x y z : V⦄ (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z),
    ((σ.get x y hxy ^^ σ.get x z hxz) ^^ σ.get y z hyz) = false

/-- The two fibers of `side` realize the signing: an edge is negative exactly when it
joins different fibers, and positive exactly when it stays in one fiber. -/
def IsInducedBy {V : Type*} {G : SimpleGraph V} (σ : EdgeLabeling G Bool) (side : V → Bool) :
    Prop := ∀ ⦃x y : V⦄ (h : G.Adj x y), σ.get x y h = (side x ^^ side y)

/-- A triangle crosses between the two classes an even number of times. -/
theorem IsInducedBy.isTriangleBalanced {V : Type*} {G : SimpleGraph V}
    {σ : EdgeLabeling G Bool} {side : V → Bool} (h : σ.IsInducedBy side) :
    σ.IsTriangleBalanced := by
  intro x y z hxy hxz hyz
  rw [h hxy, h hxz, h hyz]
  cases side x <;> cases side y <;> cases side z <;> rfl

end SimpleGraph.EdgeLabeling

namespace SimpleGraph.TopEdgeLabeling

/-- Put the pivot on side `false` and each other vertex on the side named by the sign of
its edge to the pivot. Thus the `false` fiber consists of the pivot and its positive neighbors. -/
def pivotSide {V : Type*} [DecidableEq V] (σ : TopEdgeLabeling V Bool) (p x : V) : Bool :=
  if h : p = x then false else σ.get p x h

/-- If every triangle is balanced, the signs incident to any chosen pivot determine
classes that realize the entire signing. -/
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

/-- **Structural balance theorem.** A nonempty complete signed graph has an even number of
negative edges on every triangle if and only if its vertices admit at most two classes,
with positive edges within classes and negative edges between classes. -/
theorem isTriangleBalanced_iff_exists_isInducedBy {V : Type*} [Nonempty V]
    (σ : TopEdgeLabeling V Bool) :
    σ.IsTriangleBalanced ↔ ∃ side : V → Bool, σ.IsInducedBy side := by
  classical
  obtain ⟨p⟩ := ‹Nonempty V›
  exact ⟨fun h ↦ ⟨σ.pivotSide p, isInducedBy_pivotSide h p⟩,
    fun ⟨_, h⟩ ↦ h.isTriangleBalanced⟩

end SimpleGraph.TopEdgeLabeling
