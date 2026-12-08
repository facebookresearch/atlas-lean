/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniconnectedSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UniconnectedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UniconnectedSubgraphInstance) :
    uniconnectedSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ UniconnectedSubgraphFeasible i := by
  simp [uniconnectedSubgraphDec, bitDecode_bitEncode]

/-- Two nonempty duplicate-free lists over `Fin 2` with the same first and the same last entry are
equal. -/
private theorem eq_of_head_getLast {p q : List (Fin 2)} (hp : p.Nodup) (hq : q.Nodup)
    (hh : p.head? = q.head?) (hl : p.getLast? = q.getLast?) (hp0 : p ≠ []) : p = q := by
  have lp := hp.length_le_card
  have lq := hq.length_le_card
  simp only [Fintype.card_fin] at lp lq
  match p, q, lp, lq with
  | [], _, _, _ => exact absurd rfl hp0
  | [a], [], _, _ => simp at hh
  | [a], [c], _, _ => simpa using hh
  | [a], [c, d], _, _ =>
    simp at hh hl hq
    exact absurd (hh.symm.trans hl) hq
  | [a, b], [], _, _ => simp at hh
  | [a, b], [c], _, _ =>
    simp at hh hl hp
    exact absurd (hh.trans hl.symm) hp
  | [a, b], [c, d], _, _ =>
    simp at hh hl
    rw [hh, hl]
  | _ :: _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _ :: _, _, h => simp at h

/-- The single arc `0 → 1`, kept, has one directed path between any two vertices. -/
private theorem feasible_arc :
    UniconnectedSubgraphFeasible ((2, [(0, 1)], 1) : UniconnectedSubgraphInstance) := by
  refine ⟨Graph _, le_rfl, ?_, fun p q hp hq hh hl => eq_of_head_getLast hp.2.1 hq.2.1 hh hl hp.1⟩
  have : {a : Fin 2 × Fin 2 | (Graph ((2, [(0, 1)], 1) : UniconnectedSubgraphInstance)).Adj a.1 a.2} =
      {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [Graph]
  rw [this, Set.ncard_singleton]

/-- The single arc `0 → 1` is a uniconnected subgraph with one arc. -/
example :
    uniconnectedSubgraphDec (bitEncode ((2, [(0, 1)], 1) : UniconnectedSubgraphInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_arc⟩

/-- A directed path is a nonempty duplicate-free list along arcs. -/
example : IsDirectedPath (Graph ((3, [(0, 1), (1, 2)], 1) : UniconnectedSubgraphInstance))
      [0, 1, 2] ∧
    ¬ IsDirectedPath (Graph ((3, [(0, 1), (1, 2)], 1) : UniconnectedSubgraphInstance)) [0, 2] := by
  refine ⟨⟨by simp, by decide, by simp [Graph]⟩, fun h => ?_⟩
  simp [IsDirectedPath, Graph] at h

/-- The bound `0` is malformed, although keeping no arc is uniconnected. -/
example :
    UniconnectedSubgraphFeasible ((2, [(0, 1)], 0) : UniconnectedSubgraphInstance) ∧
      uniconnectedSubgraphDec (bitEncode ((2, [(0, 1)], 0) : UniconnectedSubgraphInstance)) =
        false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0) : UniconnectedSubgraphInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Graph _, le_rfl, Nat.zero_le _, fun p q hp hq hh hl =>
      eq_of_head_getLast hp.2.1 hq.2.1 hh hl hp.1⟩,
    by simp [uniconnectedSubgraphDec, bitDecode_bitEncode, hw]⟩

/-- A bound above the number of arcs, and a loop, are malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 2) : UniconnectedSubgraphInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 1) : UniconnectedSubgraphInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : uniconnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := UniconnectedSubgraphInstance) [true] = none := rfl
  simp [uniconnectedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.UniconnectedSubgraph
