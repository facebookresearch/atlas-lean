/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntervalNumberAtMostKDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (t : ℕ) (i : IntervalNumberAtMostKInstance) :
    intervalNumberAtMostKDec t (bitEncode i) = true ↔
      WellFormed i ∧ IntervalNumberAtMostKFeasible t i := by
  simp [intervalNumberAtMostKDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : IntervalNumberAtMostKInstance := (2, [(0, 1)])

/-- Two vertices and no edge. -/
private abbrev empty2 : IntervalNumberAtMostKInstance := (2, [])

/-- The edge is well formed. -/
private theorem edge_wellFormed : WellFormed edge := by unfold WellFormed; decide

/-- The two vertices of the edge are adjacent. -/
private theorem edge_adj (u v : Fin 2) (h : u ≠ v) : (Graph edge).Adj u v := by
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- With one interval per vertex the edge is an interval graph: both get `[0, 0]`. -/
private theorem edge_feasible : IntervalNumberAtMostKFeasible 1 edge := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun u v huv => ?_⟩
  simp only [edge_adj u v huv, true_iff]
  exact ⟨0, by simp⟩

/-- The decision problem for `t = 1` accepts the edge. -/
example : intervalNumberAtMostKDec 1 (bitEncode edge) = true := by
  simp [intervalNumberAtMostKDec, bitDecode_bitEncode, edge_wellFormed, edge_feasible]

/-- With no intervals the unions are empty, so no two vertices can be adjacent. -/
private theorem edge_not_zero : ¬ IntervalNumberAtMostKFeasible 0 edge := by
  rintro ⟨l, r, -, h⟩
  obtain ⟨x, hx⟩ := (h 0 1 (by decide)).1 (edge_adj 0 1 (by decide))
  simp at hx

/-- The decision problem for `t = 0` rejects the well-formed edge. -/
example : WellFormed edge ∧ intervalNumberAtMostKDec 0 (bitEncode edge) = false :=
  ⟨edge_wellFormed, by simp [intervalNumberAtMostKDec, bitDecode_bitEncode, edge_not_zero]⟩

/-- Non-adjacent vertices need disjoint unions: `[0, 0]` and `[1, 1]` represent two isolated
vertices. -/
example : IntervalNumberAtMostKFeasible 1 empty2 := by
  refine ⟨fun v _ => (v : ℝ), fun v _ => (v : ℝ), fun _ _ => le_rfl, fun u v huv => ?_⟩
  have hadj : ¬ (Graph empty2).Adj u v := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [hadj, false_iff, Set.not_nonempty_iff_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Icc, exists_const,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2 h2'
  have huv' : ((u : ℕ) : ℝ) = ((v : ℕ) : ℝ) := le_antisymm (h1.1.trans h2') (h2.trans h1.2)
  exact huv (Fin.ext (by exact_mod_cast huv'))

/-- Malformed: a self-loop. The graph drops it, so the feasibility predicate accepts the
instance even with `t = 0`; `WellFormed` rejects it. -/
example : IntervalNumberAtMostKFeasible 0 ((1, [(0, 0)]) : IntervalNumberAtMostKInstance) ∧
    intervalNumberAtMostKDec 0 (bitEncode ((1, [(0, 0)]) : IntervalNumberAtMostKInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : IntervalNumberAtMostKInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ j => j.elim0, fun u v huv => ?_⟩, ?_⟩
  · exact absurd (Subsingleton.elim u v) huv
  · simp [intervalNumberAtMostKDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (t : ℕ) : intervalNumberAtMostKDec t [true] = false := by
  have h : bitDecode (α := IntervalNumberAtMostKInstance) [true] = none := rfl
  simp [intervalNumberAtMostKDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntervalNumberAtMostK
