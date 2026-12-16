/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSteinerNetworkDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSteinerNetwork

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : GeneralizedSteinerNetworkInstance) :
    generalizedSteinerNetworkDec (bitEncode i) = true ↔ WellFormed i ∧ GeneralizedSteinerNetworkFeasible i := by
  simp [generalizedSteinerNetworkDec, bitDecode_bitEncode]

/-- The edge `0 - 1` of weight `w` and capacity `1`, one path required from `0` to `1`, and the
bound `1`. -/
private abbrev one (w : ℕ) : GeneralizedSteinerNetworkInstance :=
  (2, [(0, 1, w, 1)], [(0, 1, 1)], 1)

/-- In the graph of `one w` the vertices `0` and `1` are adjacent. -/
private theorem one_adj (w : ℕ) : (Graph (one w)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Any walk between distinct vertices of `one w` uses the edge `0 - 1`. -/
private theorem one_mem_edges (w : ℕ) {a b : Fin 2} (p : (Graph (one w)).Walk a b) (hab : a ≠ b) :
    s(0, 1) ∈ p.edges.map (Sym2.map Fin.val) := by
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ x _ h _ =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.mem_cons]
    left
    revert h
    fin_cases a <;> fin_cases x <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, Sym2.eq_swap]

/-- With weight `1`, buying the edge once routes the one required path. -/
private theorem one_feasible : GeneralizedSteinerNetworkFeasible (one 1) := by
  refine ⟨fun _ => 1, fun k => by fin_cases k; decide, by simp, fun q hq ha hb => ?_⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨fun _ => ⟨(one_adj 1).toWalk, by simp⟩, fun _ =>
    (Finset.card_le_univ _).trans (by simp)⟩

/-- With weight `2` the bound `1` buys nothing, yet the one required path must use the edge. -/
private theorem two_not_feasible : ¬ GeneralizedSteinerNetworkFeasible (one 2) := by
  rintro ⟨f, -, hcost, hreq⟩
  have hf : f 0 = 0 := by
    simp at hcost
    omega
  obtain ⟨paths, hp⟩ := hreq (0, 1, 1) (by simp) (by decide) (by decide)
  have h0 := hp 0
  rw [hf, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 (Finset.mem_univ 0) (one_mem_edges 2 (paths 0).1 (by decide))

/-- The decision problem accepts one edge of weight `1` with bound `1`. -/
example : generalizedSteinerNetworkDec (bitEncode (one 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible⟩

/-- It rejects one edge of weight `2` with bound `1`, a well-formed instance whose requirement
cannot be met within the budget. -/
example : WellFormed (one 2) ∧ generalizedSteinerNetworkDec (bitEncode (one 2)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [generalizedSteinerNetworkDec, bitDecode_bitEncode, two_not_feasible]⟩

/-- It rejects a malformed feasible instance: a requirement from `0` to itself is met by the
trivial path with nothing bought, and only the distinct-endpoints check rejects it. -/
example : GeneralizedSteinerNetworkFeasible
      ((2, [(0, 1, 1, 1)], [(0, 0, 1)], 1) : GeneralizedSteinerNetworkInstance) ∧
    generalizedSteinerNetworkDec
      (bitEncode ((2, [(0, 1, 1, 1)], [(0, 0, 1)], 1) : GeneralizedSteinerNetworkInstance)) =
        false := by
  have hw :
      ¬ WellFormed ((2, [(0, 1, 1, 1)], [(0, 0, 1)], 1) : GeneralizedSteinerNetworkInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => by simp, by simp, fun q hq ha hb => ?_⟩, by
    simp [generalizedSteinerNetworkDec, bitDecode_bitEncode, hw]⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨fun _ => ⟨SimpleGraph.Walk.nil, by simp⟩, fun _ => by simp⟩

/-- A requirement with an endpoint out of range is skipped by feasibility, so well formedness
must reject it. -/
example : GeneralizedSteinerNetworkFeasible
      ((2, [(0, 1, 1, 1)], [(0, 5, 1)], 1) : GeneralizedSteinerNetworkInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1, 1)], [(0, 5, 1)], 1) : GeneralizedSteinerNetworkInstance) := by
  refine ⟨⟨fun _ => 0, fun _ => by simp, by simp, fun q hq ha hb => ?_⟩, by
    unfold WellFormed; decide⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact absurd hb (by decide)

/-- Malformed: the bound `0`. -/
example :
    ¬ WellFormed ((2, [(0, 1, 1, 1)], [(0, 1, 1)], 0) : GeneralizedSteinerNetworkInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : generalizedSteinerNetworkDec [true] = false := by
  have h : bitDecode (α := GeneralizedSteinerNetworkInstance) [true] = none := rfl
  simp [generalizedSteinerNetworkDec, h]

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSteinerNetwork
