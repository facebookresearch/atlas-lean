/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphMinorTestingDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphMinorTestingInstance) :
    graphMinorTestingDec (bitEncode i) = true ↔ WellFormed i ∧ GraphMinorTestingFeasible i := by
  simp [graphMinorTestingDec, bitDecode_bitEncode]

/-- One minor step never adds a vertex. -/
private theorem card_le_of_step {H G : MetaMathlibExt.FinGraph}
    (h : MetaMathlibExt.MinorStep H G) : Nat.card H.V ≤ Nat.card G.V := by
  have := H.fin
  have := G.fin
  cases h with
  | iso e => exact (Nat.card_congr e.toEquiv).le
  | deleteVertex f => exact Nat.card_le_card_of_injective f f.injective
  | deleteEdge e => exact (Nat.card_congr e).le
  | contractEdge f hsurj => exact Nat.card_le_card_of_surjective f hsurj

/-- A minor has at most as many vertices as the graph it comes from. -/
private theorem card_le_of_isMinor {H G : MetaMathlibExt.FinGraph}
    (h : MetaMathlibExt.IsMinor H G) : Nat.card H.V ≤ Nat.card G.V := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (card_le_of_step hs)

/-- The single edge `0 - 1` as `G`, and the one-vertex graph as `H`. -/
private abbrev yes : GraphMinorTestingInstance := (2, [(0, 1)], 1, [])

/-- The one-vertex graph as `G`, and two vertices with no edge as `H`. -/
private abbrev no : GraphMinorTestingInstance := (1, [], 2, [])

/-- The instance `yes` is well formed. -/
example : WellFormed yes := by unfold WellFormed; decide

/-- The instance `no` is well formed. -/
example : WellFormed no := by unfold WellFormed; decide

/-- Contracting the edge `0 - 1` of `G` gives the one-vertex graph `H`. -/
private theorem contract_feasible (E : List (ℕ × ℕ)) (h01 : (0, 1) ∈ E) :
    GraphMinorTestingFeasible (2, E, 1, []) := by
  refine MetaMathlibExt.IsMinor.of_step (.contractEdge _ _ (fun (_ : Fin 2) => (0 : Fin 1))
    (fun _ => ⟨(0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩) (0 : Fin 2) (1 : Fin 2) ?_
    (by show (0 : Fin 2) ≠ 1; decide) rfl ?_ ?_)
  · show (Cslib.Complexity.Karp.edgeGraph 2 E).Adj 0 1
    simp [Cslib.Complexity.Karp.edgeGraph, h01]
  · intro x y _
    change Fin 2 at x y
    change x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    fin_cases x <;> fin_cases y <;> decide
  · intro u v
    change Fin 1 at u v
    obtain rfl : u = v := Subsingleton.elim _ _
    simp [patternGraph]

/-- The instance `yes` is feasible: contract its only edge. -/
private theorem yes_feasible : GraphMinorTestingFeasible yes := contract_feasible _ (by simp)

/-- The instance `no` is infeasible: a minor never has more vertices than its host. -/
private theorem no_not_feasible : ¬ GraphMinorTestingFeasible no := by
  intro h
  have := card_le_of_isMinor h
  simp [hostGraph, patternGraph] at this

/-- Every graph is a minor of itself. -/
example : GraphMinorTestingFeasible (2, [(0, 1)], 2, [(0, 1)]) :=
  MetaMathlibExt.IsMinor.refl _

/-- The decision problem accepts the encoding of `yes`. -/
example : graphMinorTestingDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [graphMinorTestingDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the encoding of `no`, a well-formed instance whose pattern is too large. -/
example : graphMinorTestingDec (bitEncode no) = false := by
  simp [graphMinorTestingDec, bitDecode_bitEncode, no_not_feasible]

/-- It rejects a malformed feasible instance: listing the host edge twice leaves the host graph,
and so feasibility, unchanged, and only well formedness rejects it. -/
example : GraphMinorTestingFeasible (2, [(0, 1), (0, 1)], 1, []) ∧
    graphMinorTestingDec
      (bitEncode ((2, [(0, 1), (0, 1)], 1, []) : GraphMinorTestingInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], 1, []) : GraphMinorTestingInstance) := by
    unfold WellFormed; decide
  exact ⟨contract_feasible _ (by simp), by simp [graphMinorTestingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a loop in the pattern graph. -/
example : ¬ WellFormed (1, [], 1, [(0, 0)]) := by unfold WellFormed; decide

/-- Malformed: a host endpoint outside the host's vertices. -/
example : ¬ WellFormed (1, [(0, 1)], 1, []) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphMinorTestingDec [true] = false := by
  have h : bitDecode (α := GraphMinorTestingInstance) [true] = none := rfl
  simp [graphMinorTestingDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphMinorTesting
