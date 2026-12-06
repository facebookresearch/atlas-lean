/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedBandwidthDefs

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedBandwidthInstance) :
    directedBandwidthDec (bitEncode i) = true ↔ WellFormed i ∧ DirectedBandwidthFeasible i := by
  simp [directedBandwidthDec, bitDecode_bitEncode]

/-- If every arc increases the vertex number, the arcs have no directed cycle. -/
private theorem acyclic_of_increasing (A : List (ℕ × ℕ)) (hA : ∀ a ∈ A, a.1 < a.2) :
    ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
  intro v h
  have key : ∀ {x y}, Relation.TransGen (fun u w => (u, w) ∈ A) x y → x < y := by
    intro x y hxy
    induction hxy with
    | single hab => exact hA _ hab
    | tail _ hbc ih => exact ih.trans (hA _ hbc)
  exact lt_irrefl _ (key h)

/-- The arc `0 → 1` with bound `1`. -/
private abbrev arc : DirectedBandwidthInstance := (2, [(0, 1)], 1)

/-- The transitive triangle `0 → 1 → 2`, `0 → 2`, with bound `K`. -/
private abbrev trans3 (K : ℕ) : DirectedBandwidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The order `0, 1` keeps the arc forward with stretch `1`. -/
private theorem arc_feasible : DirectedBandwidthFeasible arc :=
  ⟨[0, 1], by decide, by decide⟩

/-- The decision problem accepts the arc with bound `1`. -/
example : directedBandwidthDec (bitEncode arc) = true := by
  have hw : WellFormed arc :=
    ⟨by decide, acyclic_of_increasing _ (by decide), by decide, by decide⟩
  simp [directedBandwidthDec, bitDecode_bitEncode, hw, arc_feasible]

/-- Arcs must point forward: the reversed order puts the arc backwards. -/
example : ¬ (∀ a ∈ arc.2.1, [1, 0].idxOf a.1 < [1, 0].idxOf a.2) := by decide

/-- Forward arcs force `0, 1, 2` in this order, which stretches `0 → 2` to `2`. -/
private theorem trans3_infeasible : ¬ DirectedBandwidthFeasible (trans3 1) := by
  rintro ⟨perm, -, h⟩
  have h01 := h (0, 1) (by simp)
  have h12 := h (1, 2) (by simp)
  have h02 := h (0, 2) (by simp)
  simp only at h01 h12 h02
  change _ ∧ _ ≤ 1 at h02
  omega

/-- The decision problem rejects the well-formed transitive triangle with bound `1`. -/
example : WellFormed (trans3 1) ∧ directedBandwidthDec (bitEncode (trans3 1)) = false := by
  refine ⟨⟨by decide, acyclic_of_increasing _ (by decide), by decide, by decide⟩, ?_⟩
  simp [directedBandwidthDec, bitDecode_bitEncode, trans3_infeasible]

/-- Well-formedness requires an acyclic digraph: the two-cycle is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : DirectedBandwidthInstance) := by
  rintro ⟨-, hac, -⟩
  exact hac 0 (Relation.TransGen.tail (Relation.TransGen.single (b := 1) (by simp)) (by simp))

/-- Well-formedness requires `K ≤ n`: the arc is feasible with bound `3` but malformed. -/
example : DirectedBandwidthFeasible ((2, [(0, 1)], 3) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 3) : DirectedBandwidthInstance) :=
  ⟨⟨[0, 1], by decide, by decide⟩, fun h => absurd h.2.2.2 (by decide)⟩

/-- Malformed: the bound `0`, a loop, and a repeated arc. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 1) : DirectedBandwidthInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : DirectedBandwidthInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.1 (by decide),
    fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedBandwidthDec [true] = false := by
  have h : bitDecode (α := DirectedBandwidthInstance) [true] = none := rfl
  simp [directedBandwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth
