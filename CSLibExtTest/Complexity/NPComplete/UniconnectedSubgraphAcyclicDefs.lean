/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniconnectedSubgraphAcyclicDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UniconnectedSubgraphAcyclic

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UniconnectedSubgraph (UniconnectedSubgraphInstance Graph UniconnectedSubgraphFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : UniconnectedSubgraphInstance) :
    uniconnectedSubgraphAcyclicDec (bitEncode i) = true ↔ WellFormed i ∧ UniconnectedSubgraphFeasible i := by
  simp [uniconnectedSubgraphAcyclicDec, bitDecode_bitEncode]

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

/-- The single arc `0 → 1` is acyclic and is a uniconnected subgraph with one arc. -/
example :
    uniconnectedSubgraphAcyclicDec
        (bitEncode ((2, [(0, 1)], 1) : UniconnectedSubgraphInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by unfold UniconnectedSubgraph.WellFormed; decide, fun v h => ?_⟩,
    feasible_arc⟩
  have : ∀ a b, Relation.TransGen (Graph ((2, [(0, 1)], 1) : UniconnectedSubgraphInstance)).Adj
      a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => simpa [Graph] using h
    | tail _ h ih => simp [Graph] at h; omega
  have := this v v h
  omega

/-- The cycle `0 → 1 → 0` is malformed here, although keeping the arc `0 → 1` alone is a
uniconnected subgraph. -/
example :
    UniconnectedSubgraph.WellFormed
        ((2, [(0, 1), (1, 0)], 1) : UniconnectedSubgraphInstance) ∧
      uniconnectedSubgraphAcyclicDec
        (bitEncode ((2, [(0, 1), (1, 0)], 1) : UniconnectedSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : UniconnectedSubgraphInstance) :=
    fun h => h.2 0 (.tail (b := 1) (.single (by simp [Graph])) (by simp [Graph]))
  exact ⟨by unfold UniconnectedSubgraph.WellFormed; decide,
    by simp [uniconnectedSubgraphAcyclicDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : uniconnectedSubgraphAcyclicDec [true] = false := by
  have h : bitDecode (α := UniconnectedSubgraphInstance) [true] = none := rfl
  simp [uniconnectedSubgraphAcyclicDec, h]

end MetaMathlibExt.Complexity.NPComplete.UniconnectedSubgraphAcyclic
