/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PlanarSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PlanarSubgraphInstance) :
    planarSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ PlanarSubgraphFeasible i := by
  simp [planarSubgraphDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is planar, drawn on the x-axis. -/
private theorem isPlanar_edge :
    (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => ?_, fun v w h => ?_,
    fun v w x y hvw hxy hne => ?_⟩
  · simpa [Fin.ext_iff] using congrArg Prod.fst h
  · simpa [Fin.ext_iff] using h.ne
  · exfalso
    apply hne
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      simp_all [Cslib.Complexity.Karp.edgeGraph, Set.pair_comm]

/-- The single edge `0 - 1` is a planar subgraph with one edge. -/
example :
    planarSubgraphDec (bitEncode ((2, [(0, 1)], 1) : PlanarSubgraphInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 1)], List.Sublist.refl _, le_rfl,
    isPlanar_edge⟩

/-- A bound above the number of edges is malformed. -/
example :
    planarSubgraphDec (bitEncode ((2, [(0, 1)], 2) : PlanarSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : PlanarSubgraphInstance) := by
    unfold WellFormed; decide
  simp [planarSubgraphDec, bitDecode_bitEncode, hw]

/-- The bound `0`, and an edge listed in both orientations, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : PlanarSubgraphInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PlanarSubgraphInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarSubgraphDec [true] = false := by
  have h : bitDecode (α := PlanarSubgraphInstance) [true] = none := rfl
  simp [planarSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarSubgraph
