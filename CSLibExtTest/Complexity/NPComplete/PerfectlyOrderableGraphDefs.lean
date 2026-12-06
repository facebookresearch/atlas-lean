/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PerfectlyOrderableGraphDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PerfectlyOrderableGraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PerfectlyOrderableGraphInstance) :
    perfectlyOrderableGraphDec (bitEncode i) = true ↔ WellFormed i ∧ PerfectlyOrderableGraphFeasible i := by
  simp [perfectlyOrderableGraphDec, bitDecode_bitEncode]

/-- A graph on two vertices has no induced path on four vertices, so every order is perfect. -/
private theorem isPerfectOrder_two (es : List (ℕ × ℕ)) (rank : Fin 2 → ℕ) :
    IsPerfectOrder (Graph (2, es)) rank := by
  intro a b c d hab hbc hcd hac hbd had
  exfalso
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- The single edge `0 - 1` is perfectly orderable. -/
example :
    perfectlyOrderableGraphDec (bitEncode ((2, [(0, 1)]) : PerfectlyOrderableGraphInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Fin.val, Fin.val_injective,
    isPerfectOrder_two _ _⟩

/-- The ranks `0, 1, 3, 2` on the path `0 - 1 - 2 - 3` are not a perfect order: `0` comes
before `1` and `3` before `2`. -/
example :
    ¬ IsPerfectOrder (Graph ((4, [(0, 1), (1, 2), (2, 3)]) : PerfectlyOrderableGraphInstance))
      ![0, 1, 3, 2] := by
  intro h
  exact h 0 1 2 3 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) (by simp)

/-- An edge listed in both orientations is malformed, although its graph is perfectly
orderable. -/
example :
    PerfectlyOrderableGraphFeasible ((2, [(0, 1), (1, 0)]) : PerfectlyOrderableGraphInstance) ∧
      perfectlyOrderableGraphDec
        (bitEncode ((2, [(0, 1), (1, 0)]) : PerfectlyOrderableGraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : PerfectlyOrderableGraphInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Fin.val, Fin.val_injective, isPerfectOrder_two _ _⟩,
    by simp [perfectlyOrderableGraphDec, bitDecode_bitEncode, hw]⟩

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(0, 0)]) : PerfectlyOrderableGraphInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : perfectlyOrderableGraphDec [true] = false := by
  have h : bitDecode (α := PerfectlyOrderableGraphInstance) [true] = none := rfl
  simp [perfectlyOrderableGraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.PerfectlyOrderableGraph
