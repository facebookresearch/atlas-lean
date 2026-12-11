/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RootedTreeArrangementInstance) :
    rootedTreeArrangementDec (bitEncode i) = true ↔ WellFormed i ∧ RootedTreeArrangementFeasible i := by
  simp [rootedTreeArrangementDec, bitDecode_bitEncode]

/-- One vertex and no edges cost `0`. -/
private theorem feasible_one (K : ℕ) :
    RootedTreeArrangementFeasible ((1, [], K) : RootedTreeArrangementInstance) := by
  refine ⟨⊥, .of_subsingleton, 0, id, Function.injective_id, fun u v h => ?_, ?_⟩
  · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  · have : (Graph ((1, [], K) : RootedTreeArrangementInstance)).edgeSet = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    simp [arrangementCost, this]

/-- One vertex and no edges, with the bound `1`, are accepted. -/
example :
    rootedTreeArrangementDec (bitEncode ((1, [], 1) : RootedTreeArrangementInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one 1⟩

/-- The bound `0` is malformed, although a single vertex costs `0`. -/
example :
    RootedTreeArrangementFeasible ((1, [], 0) : RootedTreeArrangementInstance) ∧
      rootedTreeArrangementDec (bitEncode ((1, [], 0) : RootedTreeArrangementInstance)) =
        false := by
  have hw : ¬ WellFormed ((1, [], 0) : RootedTreeArrangementInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_one 0, by simp [rootedTreeArrangementDec, bitDecode_bitEncode, hw]⟩

/-- An edge listed in both orientations, and an endpoint out of range, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : RootedTreeArrangementInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 1) : RootedTreeArrangementInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : rootedTreeArrangementDec [true] = false := by
  have h : bitDecode (α := RootedTreeArrangementInstance) [true] = none := rfl
  simp [rootedTreeArrangementDec, h]

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
