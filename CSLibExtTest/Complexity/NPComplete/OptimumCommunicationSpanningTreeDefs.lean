/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimumCommunicationSpanningTreeDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OptimumCommunicationSpanningTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimumCommunicationSpanningTreeInstance) :
    optimumCommunicationSpanningTreeDec (bitEncode i) = true ↔ WellFormed i ∧ OptimumCommunicationSpanningTreeFeasible i := by
  simp [optimumCommunicationSpanningTreeDec, bitDecode_bitEncode]

/-- `weight` and `requirement` read entry `(u, v)` of their matrices. -/
example :
    weight ((2, [[0, 4], [4, 0]], [[0, 7], [7, 0]], 0) : OptimumCommunicationSpanningTreeInstance)
        0 1 = 4 ∧
      requirement ((2, [[0, 4], [4, 0]], [[0, 7], [7, 0]], 0) :
        OptimumCommunicationSpanningTreeInstance) 1 0 = 7 := by
  decide

/-- One vertex is a tree with no pairs to serve, of cost `0`. -/
example :
    optimumCommunicationSpanningTreeDec
        (bitEncode ((1, [[0]], [[0]], 0) : OptimumCommunicationSpanningTreeInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed SymmetricZeroDiagonal; decide, ⊥,
    .of_subsingleton, fun u v => (Subsingleton.elim u v) ▸ .nil, fun u v => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim u v
    exact .nil
  · simp

/-- On two vertices with weight and requirement `1`, the only tree is the edge, of cost `1`,
above the bound `0`. -/
example :
    WellFormed ((2, [[0, 1], [1, 0]], [[0, 1], [1, 0]], 0) :
        OptimumCommunicationSpanningTreeInstance) ∧
      optimumCommunicationSpanningTreeDec (bitEncode ((2, [[0, 1], [1, 0]], [[0, 1], [1, 0]], 0) :
        OptimumCommunicationSpanningTreeInstance)) = false := by
  have hf : ¬ OptimumCommunicationSpanningTreeFeasible
      ((2, [[0, 1], [1, 0]], [[0, 1], [1, 0]], 0) : OptimumCommunicationSpanningTreeInstance) := by
    rintro ⟨T, -, P, -, hB⟩
    have hne : (P 0 1).darts ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [SimpleGraph.Walk.length_darts] at this
      exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero this) (by decide)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    have hw : weight ((2, [[0, 1], [1, 0]], [[0, 1], [1, 0]], 0) :
        OptimumCommunicationSpanningTreeInstance) d.fst d.snd = 1 := by
      have hne := d.adj.ne
      revert hne
      generalize d.fst = a
      generalize d.snd = b
      fin_cases a <;> fin_cases b <;> decide
    have h1 : 1 ≤ walkWeight _ (P 0 1) := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun d : T.Dart =>
        weight ((2, [[0, 1], [1, 0]], [[0, 1], [1, 0]], 0) :
          OptimumCommunicationSpanningTreeInstance) d.fst d.snd) hd)
      unfold walkWeight
      omega
    simp [Fin.sum_univ_two, requirement] at hB
    omega
  exact ⟨by unfold WellFormed SymmetricZeroDiagonal; decide,
    by simp [optimumCommunicationSpanningTreeDec, bitDecode_bitEncode, hf]⟩

/-- An asymmetric weight matrix is malformed. -/
example :
    optimumCommunicationSpanningTreeDec (bitEncode ((2, [[0, 1], [2, 0]], [[0, 1], [1, 0]], 5) :
      OptimumCommunicationSpanningTreeInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[0, 1], [2, 0]], [[0, 1], [1, 0]], 5) :
      OptimumCommunicationSpanningTreeInstance) := by
    unfold WellFormed SymmetricZeroDiagonal; decide
  simp [optimumCommunicationSpanningTreeDec, bitDecode_bitEncode, hw]

/-- No vertices, and a nonzero diagonal requirement, are malformed. -/
example : ¬ WellFormed ((0, [], [], 0) : OptimumCommunicationSpanningTreeInstance) ∧
    ¬ WellFormed ((1, [[0]], [[1]], 0) : OptimumCommunicationSpanningTreeInstance) := by
  constructor <;> (unfold WellFormed SymmetricZeroDiagonal; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimumCommunicationSpanningTreeDec [true] = false := by
  have h : bitDecode (α := OptimumCommunicationSpanningTreeInstance) [true] = none := rfl
  simp [optimumCommunicationSpanningTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimumCommunicationSpanningTree
