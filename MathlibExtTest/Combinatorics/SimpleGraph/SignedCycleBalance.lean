/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance

/-!
# Tests for balance of signed graphs and the parity of cycles

Examples on the triangle `⊤ : SimpleGraph (Fin 3)`: a signing with one negative edge is not
balanced and its triangle is an odd cycle; a signing with two negative edges is balanced; the
triangle is not bipartite, while the single edge on `Fin 2` is; inducing assignments of a
connected graph are equal or complementary.
-/

@[expose] public section

namespace MathlibExtTest.SignedCycleBalance

open SimpleGraph

theorem adj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
theorem adj12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
theorem adj20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide

/-- The triangle on `Fin 3` as a closed walk `0 → 1 → 2 → 0` of the complete graph. -/
def tri : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := .cons adj01 (.cons adj12 (.cons adj20 .nil))

theorem tri_edges : tri.edges = [s(0, 1), s(1, 2), s(2, 0)] := rfl

theorem tri_isCycle : tri.IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).2 ⟨?_, ?_⟩
  · simp [Walk.cons_isPath_iff]
  · simp

/-- One negative edge `s(0, 1)`. -/
def oneNeg : Sym2 (Fin 3) → Bool := fun e => decide (e = s(0, 1))

/-- Two negative edges `s(0, 1)` and `s(1, 2)`. -/
def twoNeg : Sym2 (Fin 3) → Bool := fun e => decide (e = s(0, 1) ∨ e = s(1, 2))

example : tri.edges.countP oneNeg = 1 := by rw [tri_edges]; decide
example : tri.edges.countP twoNeg = 2 := by rw [tri_edges]; decide
example : tri.length = 3 := rfl

/-- With one negative edge no assignment induces the signing (checked on the three edges). -/
example : ¬ ∃ side : Fin 3 → Bool, ∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v →
    oneNeg s(u, v) = (side u ^^ side v) := by
  rintro ⟨side, h⟩
  have h01 := h (u := 0) (v := 1) (by decide)
  have h12 := h (u := 1) (v := 2) (by decide)
  have h02 := h (u := 0) (v := 2) (by decide)
  revert h01 h12 h02
  cases side 0 <;> cases side 1 <;> cases side 2 <;> decide

/-- Harary's theorem turns the failure of balance into an odd cycle. -/
example : ¬ ∀ (v : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk v v), c.IsCycle →
    Even (c.edges.countP oneNeg) := fun h => by
  have := h 0 tri tri_isCycle
  revert this
  rw [tri_edges]
  decide

/-- With two negative edges the assignment `![true, false, true]` induces the signing, so every
cycle has an even number of negative edges. -/
example : ∀ (v : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk v v), c.IsCycle →
    Even (c.edges.countP twoNeg) :=
  (exists_side_iff_forall_isCycle_even twoNeg).1
    ⟨fun v => decide (v ≠ 1), by intro u v h; revert u v; decide⟩

/-- The cycle form: the triangle has an inducing assignment for `twoNeg` but not for `oneNeg`. -/
example : ∃ side : Fin 3 → Bool, ∀ d ∈ tri.darts, twoNeg d.edge = (side d.fst ^^ side d.snd) :=
  (Walk.IsCycle.exists_side_iff_even twoNeg tri_isCycle).2 (by rw [tri_edges]; decide)

example : ¬ ∃ side : Fin 3 → Bool, ∀ d ∈ tri.darts,
    oneNeg d.edge = (side d.fst ^^ side d.snd) := by
  rw [Walk.IsCycle.exists_side_iff_even oneNeg tri_isCycle, tri_edges]
  decide

/-- Along the walk `0 → 1 → 2` induced by `![true, false, true]`, the parity of negative edges
compares the end sides. -/
example : Even ((Walk.cons adj01 (Walk.cons adj12 Walk.nil)).edges.countP twoNeg) ↔
    decide ((0 : Fin 3) ≠ 1) = decide ((2 : Fin 3) ≠ 1) :=
  Walk.even_countP_iff_of_forall_mem_darts (side := fun v => decide (v ≠ 1)) twoNeg _
    (by simp [twoNeg])

/-- The triangle is not bipartite; it has an odd cycle. -/
example : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rw [isBipartite_iff_forall_isCycle_even]
  intro h
  have := h 0 tri tri_isCycle
  revert this
  rw [show tri.length = 3 from rfl]
  decide

/-- A bipartite graph has only even cycles: the complete graph on `Fin 2`. -/
example : ∀ (v : Fin 2) (c : (⊤ : SimpleGraph (Fin 2)).Walk v v), c.IsCycle → Even c.length :=
  isBipartite_iff_forall_isCycle_even.1
    ⟨Coloring.mk id fun {u v} h => by simpa using h⟩

/-- Two inducing assignments of a connected graph are equal or complementary. -/
example : ∀ side₁ side₂ : Fin 3 → Bool,
    (∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → twoNeg s(u, v) = (side₁ u ^^ side₁ v)) →
    (∀ ⦃u v : Fin 3⦄, (⊤ : SimpleGraph (Fin 3)).Adj u v → twoNeg s(u, v) = (side₂ u ^^ side₂ v)) →
    side₂ = side₁ ∨ side₂ = fun v => !side₁ v :=
  fun _ _ h₁ h₂ => eq_or_eq_not_of_forall_adj (connected_top) h₁ h₂

/-- The edge labeling of the triangle with every edge `true`. -/
def allTrue : EdgeLabeling (⊤ : SimpleGraph (Fin 3)) Bool := fun _ => true

/-- The edge-labeling form: `allTrue` is induced by no assignment. -/
example : ¬ ∃ side : Fin 3 → Bool, allTrue.IsInducedBy side := by
  rw [EdgeLabeling.exists_isInducedBy_iff]
  intro h
  have := h 0 tri tri_isCycle
  revert this
  rw [tri_edges]
  simp only [allTrue, edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet, dite_not,
    Fin.isValue, imp_false, Nat.not_even_iff_odd]
  decide

end MathlibExtTest.SignedCycleBalance
