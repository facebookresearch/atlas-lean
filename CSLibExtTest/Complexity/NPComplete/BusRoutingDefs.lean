/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BusRoutingDefs
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace MetaMathlibExt.Complexity.NPComplete.BusRouting

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BusRoutingInstance) :
    busRoutingDec (bitEncode i) = true ↔ WellFormed i ∧ BusRoutingFeasible i := by
  simp [busRoutingDec, bitDecode_bitEncode]

/-- The arcs `0 → 1 → 2`. -/
private abbrev arcs : List (ℕ × ℕ) := [(0, 1), (1, 2)]

/-- Unit weights on the three pairs of the transitive closure of `arcs`. -/
private abbrev weights : List ((ℕ × ℕ) × ℕ) := [((0, 1), 1), ((1, 2), 1), ((0, 2), 1)]

/-- The chain `0 → 1 → 2` from `s = 0` to `t = 2` with unit closure weights and bound `B`. -/
private abbrev chain (B : ℕ) : BusRoutingInstance := (3, arcs, 0, 2, weights, B)

/-- Along the arcs the vertex number increases. -/
private theorem arcs_lt {u v : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ arcs) u v) :
    u < v := by
  induction h with
  | single h => simp at h; omega
  | tail _ h ih => simp at h; omega

/-- The transitive closure of the arcs is exactly the three weighted pairs. -/
private theorem arcs_closure {u v : ℕ}
    (h : Relation.TransGen (fun a b => (a, b) ∈ arcs) u v) :
    (u, v) ∈ weights.map Prod.fst := by
  induction h with
  | single h => simp at h ⊢; omega
  | tail _ h ih => simp at h ih ⊢; omega

/-- The chain is well formed. -/
private theorem chain_wellFormed (B : ℕ) (hB : 0 < B) : WellFormed (chain B) := by
  refine ⟨⟨by unfold PathWithForbiddenPairs.WellFormed toMustPairs; dsimp only; decide,
    fun v h => absurd (arcs_lt h) (lt_irrefl v), fun m hm => ?_⟩, by dsimp only; decide,
    fun u v h => arcs_closure h, hB⟩
  simp only [toMustPairs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .single (by simp [toMustPairs])
  · exact .single (by simp [toMustPairs])
  · exact .tail (.single (b := 1) (by simp [toMustPairs])) (by simp [toMustPairs])

/-- The pairs of the closure of the path `0, 1, 2`: both arcs and `(0, 2)`. -/
private theorem closure_012 : InPathClosure [0, 1, 2] 0 1 ∧ InPathClosure [0, 1, 2] 1 2 ∧
    InPathClosure [0, 1, 2] 0 2 :=
  ⟨.single (by decide), .single (by decide), .tail (.single (b := 1) (by decide)) (by decide)⟩

/-- The path `0, 2` reaches no vertex `1`, so `(0, 1)` is not in its closure. -/
private theorem not_closure_02 :
    ¬ InPathClosure [0, 2] 0 1 ∧ ¬ InPathClosure [0, 2] 1 2 := by
  have reach : ∀ {a b}, InPathClosure [0, 2] a b → a ∈ [0, 2] ∧ b ∈ [0, 2] := by
    intro a b h
    induction h with
    | single h => exact ⟨h.subset (by simp), h.subset (by simp)⟩
    | tail _ h ih => exact ⟨ih.1, h.subset (by simp)⟩
  exact ⟨fun h => by simpa using (reach h).2, fun h => by simpa using (reach h).1⟩

/-- `closureWeight` sums the weights of the pairs in the path's transitive closure: `3` for the
path `0, 1, 2`, but only the pair `(0, 2)` for the path `0, 2`. -/
example : closureWeight weights [0, 1, 2] = 3 ∧ closureWeight weights [0, 2] = 1 := by
  have h02 : InPathClosure [0, 2] 0 2 := .single (by decide)
  obtain ⟨a, b, c⟩ := closure_012
  obtain ⟨d, e⟩ := not_closure_02
  constructor <;> simp [closureWeight, a, b, c, d, e, h02]

/-- The path `0, 1, 2` collects all three unit weights. -/
private theorem chain_feasible : BusRoutingFeasible (chain 3) := by
  refine ⟨[0, 1, 2], ⟨rfl, rfl, by decide, by decide⟩, ?_⟩
  obtain ⟨a, b, c⟩ := closure_012
  simp [closureWeight, a, b, c]

/-- No path collects more than the total weight `3`. -/
private theorem chain_infeasible : ¬ BusRoutingFeasible (chain 4) := by
  rintro ⟨p, -, hp⟩
  have : closureWeight weights p ≤ 3 :=
    (List.filter_sublist.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
  change 4 ≤ closureWeight weights p at hp
  omega

/-- The decision problem accepts the chain with bound `3`. -/
example : busRoutingDec (bitEncode (chain 3)) = true := by
  simp [busRoutingDec, bitDecode_bitEncode, chain_wellFormed 3 (by decide), chain_feasible]

/-- It rejects the well-formed chain with bound `4`. -/
example : WellFormed (chain 4) ∧ busRoutingDec (bitEncode (chain 4)) = false :=
  ⟨chain_wellFormed 4 (by decide), by
    simp [busRoutingDec, bitDecode_bitEncode, chain_infeasible]⟩

/-- Malformed but feasible: without the weight of `(0, 2)` the closure pair `(0, 2)` is
unweighted; the path still collects `2`, and the decision problem rejects the instance only
through `WellFormed`. -/
example : BusRoutingFeasible (3, arcs, 0, 2, [((0, 1), 1), ((1, 2), 1)], 2) ∧
    busRoutingDec (bitEncode ((3, arcs, 0, 2, [((0, 1), 1), ((1, 2), 1)], 2) :
      BusRoutingInstance)) = false := by
  have hw : ¬ WellFormed (3, arcs, 0, 2, [((0, 1), 1), ((1, 2), 1)], 2) := fun h => by
    have := h.2.2.1 0 2 (.tail (.single (b := 1) (by simp)) (by simp))
    simp at this
  obtain ⟨a, b, -⟩ := closure_012
  exact ⟨⟨[0, 1, 2], ⟨rfl, rfl, by decide, by decide⟩, by simp [closureWeight, a, b]⟩,
    by simp [busRoutingDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a weighted pair listed twice, or the bound `0`. -/
example : ¬ WellFormed (3, arcs, 0, 2, weights ++ [((0, 1), 1)], 3) ∧ ¬ WellFormed (chain 0) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : busRoutingDec [true] = false := by
  have h : bitDecode (α := BusRoutingInstance) [true] = none := rfl
  simp [busRoutingDec, h]

end MetaMathlibExt.Complexity.NPComplete.BusRouting
