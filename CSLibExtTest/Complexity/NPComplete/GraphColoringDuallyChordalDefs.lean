/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open IndependentSetDuallyChordal (DuallyChordal IsMaximumNeighbourhoodOrdering)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    graphColoringDuallyChordalDec (bitEncode i) = true ↔ WellFormed i ∧
        GraphColoring.GraphColoringFeasible i := by
  simp [graphColoringDuallyChordalDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : GraphColoringInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle `0 - 1 - 2 - 0` with `K` colors. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (2, 0)], K)

/-- In the triangle every vertex is a maximum neighbour of itself, so the identity ordering is a
maximum neighbourhood ordering. -/
private theorem triangle_duallyChordal_zero : DuallyChordal (Graph (triangle 0)) := by
  let : DecidableRel (Graph (triangle 0)).Adj := fun u v =>
    decidable_of_iff _ (graph_adj (triangle 0) u v).symm
  exact ⟨1, by unfold IsMaximumNeighbourhoodOrdering; decide⟩

/-- The graph of the triangle does not depend on the number of colors. -/
private theorem triangle_duallyChordal (K : ℕ) : DuallyChordal (Graph (triangle K)) :=
  triangle_duallyChordal_zero

/-- The triangle with three colors: each vertex gets its own color, and the decision problem
accepts. -/
example : graphColoringDuallyChordalDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide, triangle_duallyChordal 3⟩
  have hf : GraphColoring.GraphColoringFeasible (triangle 3) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
  simp [graphColoringDuallyChordalDec, bitDecode_bitEncode, hw, hf]

/-- Any two of the triangle's vertices are adjacent, so two colors do not suffice: the decision
problem rejects. -/
example : WellFormed (triangle 2) ∧
    graphColoringDuallyChordalDec (bitEncode (triangle 2)) = false := by
  have hf : ¬ GraphColoring.GraphColoringFeasible (triangle 2) := by
    have hadj : ∀ a b : Fin 3, a ≠ b →
        ((a : ℕ), (b : ℕ)) ∈ (triangle 2).2.1 ∨ ((b : ℕ), (a : ℕ)) ∈ (triangle 2).2.1 := by decide
    rintro ⟨c⟩
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
    exact c.valid ((graph_adj _ _ _).2 ⟨hab, hadj a b hab⟩) he
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, triangle_duallyChordal 2⟩,
    by simp [graphColoringDuallyChordalDec, bitDecode_bitEncode, hf]⟩

/-- The square `0 - 1 - 2 - 3 - 0` with two colors. -/
private abbrev square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2)

/-- No vertex of the square has a maximum neighbour: the closed neighbourhoods of a vertex and of
its two neighbours cover all four vertices, while every closed neighbourhood has three. So no
ordering can start, and the square is not dually chordal. -/
private theorem square_not_duallyChordal : ¬ DuallyChordal (Graph square) := by
  let : DecidableRel (Graph square).Adj := fun u v =>
    decidable_of_iff _ (graph_adj square u v).symm
  rintro ⟨σ, h⟩
  obtain ⟨j, -, hj, hall⟩ := h 0
  have key : ∀ u m : Fin 4, (m = u ∨ (Graph square).Adj u m) → ∃ x y : Fin 4,
      (x = u ∨ (Graph square).Adj u x) ∧ (y = x ∨ (Graph square).Adj x y) ∧
        ¬ (y = m ∨ (Graph square).Adj m y) := by decide
  obtain ⟨x, y, hx, hy, hny⟩ := key (σ 0) (σ j) (hj.imp (congrArg σ) id)
  have hk : σ.symm x = 0 ∨ (Graph square).Adj (σ 0) (σ (σ.symm x)) := by
    rw [Equiv.apply_symm_apply]
    exact hx.imp (fun e => by rw [e, Equiv.symm_apply_apply]) id
  have hl : σ.symm y = σ.symm x ∨ (Graph square).Adj (σ (σ.symm x)) (σ (σ.symm y)) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hy.imp (congrArg σ.symm) id
  have := hall _ (Fin.zero_le _) hk _ (Fin.zero_le _) hl
  rw [Equiv.apply_symm_apply] at this
  exact hny (this.imp (fun e => by rw [← e, Equiv.apply_symm_apply]) id)

/-- The square is a well-formed GRAPH COLORING instance and `2`-colorable by parity, but it is not
dually chordal: the decision problem rejects it. -/
example : GraphColoring.WellFormed square ∧ GraphColoring.GraphColoringFeasible square ∧
    graphColoringDuallyChordalDec (bitEncode square) = false := by
  have hw : ¬ WellFormed square := fun h => square_not_duallyChordal h.2.2
  refine ⟨by unfold GraphColoring.WellFormed; decide,
    ⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} h => ?_⟩, by simp [graphColoringDuallyChordalDec, bitDecode_bitEncode, hw]⟩
  rw [graph_adj] at h
  fin_cases u <;> fin_cases v <;> simp_all

/-- The triangle is dually chordal and `4`-colorable, but `K` may not exceed the number of
vertices. -/
example : DuallyChordal (Graph (triangle 4)) ∧ GraphColoring.GraphColoringFeasible (triangle 4) ∧
    ¬ WellFormed (triangle 4) :=
  ⟨triangle_duallyChordal 4, ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE (by decide) v)
    fun h e => h.ne (Fin.castLE_injective _ e)⟩, fun h => absurd h.2.1.2 (by decide)⟩

/-- The empty graph with no colors is feasible and vacuously dually chordal, but `K` must be
positive. -/
example : GraphColoring.GraphColoringFeasible ((0, [], 0) : GraphColoringInstance) ∧
    DuallyChordal (Graph ((0, [], 0) : GraphColoringInstance)) ∧ ¬ WellFormed ((0, [],
        0) : GraphColoringInstance) :=
  ⟨⟨SimpleGraph.Coloring.mk (fun v => v.elim0) fun {u} => u.elim0⟩, ⟨1, fun i => i.elim0⟩,
    fun h => absurd h.2.1.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphColoringDuallyChordalDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [graphColoringDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
