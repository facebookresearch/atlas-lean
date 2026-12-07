/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumKConnectedSubgraphInstance) :
    minimumKConnectedSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumKConnectedSubgraphFeasible i := by
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode]

/-- The graph of the single edge `0 - 1` has that one edge. -/
private theorem edgeSet_edge :
    (Graph ((2, [(0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)).edgeSet = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The single edge `0 - 1` is `1`-connected with one edge. -/
example :
    minimumKConnectedSubgraphDec
        (bitEncode ((2, [(0, 1)], 1, 1) : MinimumKConnectedSubgraphInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Graph _, le_rfl,
    by rw [edgeSet_edge, Set.ncard_singleton], fun S hS => ?_⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
  have : Nonempty ((↑(∅ : Finset (Fin 2)) : Set (Fin 2))ᶜ : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨u, -⟩
  rcases v with ⟨v, -⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- The path `0 - 1 - 2` is not `2`-connected: removing the middle vertex `1` separates `0`
from `2`. -/
example :
    WellFormed ((3, [(0, 1), (1, 2)], 2, 2) : MinimumKConnectedSubgraphInstance) ∧
      minimumKConnectedSubgraphDec
        (bitEncode ((3, [(0, 1), (1, 2)], 2, 2) : MinimumKConnectedSubgraphInstance)) =
          false := by
  have hf : ¬ MinimumKConnectedSubgraphFeasible
      ((3, [(0, 1), (1, 2)], 2, 2) : MinimumKConnectedSubgraphInstance) := by
    rintro ⟨H, hH, -, hc⟩
    obtain ⟨p⟩ := (hc {1} (by decide)).preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 = 0} rfl (by simp)
    have hadj := hH d.adj
    have hs := d.snd.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    have := d.snd.1.isLt
    rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega
  exact ⟨by unfold WellFormed; decide,
    by simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hf]⟩

/-- A connectivity requirement above the number of vertices is malformed. -/
example :
    minimumKConnectedSubgraphDec
        (bitEncode ((2, [(0, 1)], 3, 1) : MinimumKConnectedSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 3, 1) : MinimumKConnectedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [minimumKConnectedSubgraphDec, bitDecode_bitEncode, hw]

/-- A connectivity requirement of `0`, and a budget above the number of edges, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, 1) : MinimumKConnectedSubgraphInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 1, 2) : MinimumKConnectedSubgraphInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumKConnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := MinimumKConnectedSubgraphInstance) [true] = none := rfl
  simp [minimumKConnectedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph
