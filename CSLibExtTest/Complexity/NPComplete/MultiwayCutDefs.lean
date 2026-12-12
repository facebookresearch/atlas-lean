/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiwayCutDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MultiwayCutInstance) :
    multiwayCutDec (bitEncode i) = true ↔ WellFormed i ∧ MultiwayCutFeasible i := by
  simp [multiwayCutDec, bitDecode_bitEncode]

/-- Terminals `0, 1` keep their own colors `0, 1`, so the edge is cut once and the bound `K ≥ 1`
is met. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) :
    MultiwayCutFeasible ((2, [(0, 1)], [0, 1], K) : MultiwayCutInstance) := by
  refine ⟨[0, 1], rfl, fun v hv => ?_, fun t ht => ?_, ?_⟩
  · change v < 2 at hv
    show [0, 1].getD v 0 < max [0, 1].length 1
    interval_cases v <;> decide
  · change t < 2 at ht
    interval_cases t <;> rfl
  · rintro ⟨cut, hs, hlen, -⟩
    have := hs.length_le
    simp only [List.length_cons, List.length_nil] at this hlen
    omega

/-- The single edge between the terminals `0` and `1` with bound `1`: accepted. -/
example : multiwayCutDec (bitEncode ((2, [(0, 1)], [0, 1], 1) : MultiwayCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], [0, 1], 1) : MultiwayCutInstance) := by
    unfold WellFormed; decide
  simp [multiwayCutDec, bitDecode_bitEncode, hw, edge_feasible 1 le_rfl]

/-- The terminals `0` and `1` get different colors, so their edge is always cut: the
well-formed bound `0` is rejected. -/
example : WellFormed ((2, [(0, 1)], [0, 1], 0) : MultiwayCutInstance) ∧
    multiwayCutDec (bitEncode ((2, [(0, 1)], [0, 1], 0) : MultiwayCutInstance)) = false := by
  have h : ¬ MultiwayCutFeasible ((2, [(0, 1)], [0, 1], 0) : MultiwayCutInstance) := by
    rintro ⟨assign, -, -, hterm, hno⟩
    have h0 : assign.getD 0 0 = 0 := hterm 0 (by decide)
    have h1 : assign.getD 1 0 = 1 := hterm 1 (by decide)
    refine hno ⟨[(0, 1)], List.Sublist.refl _, rfl, fun e he => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    show assign.getD 0 0 ≠ assign.getD 1 0
    rw [h0, h1]
    decide
  exact ⟨by unfold WellFormed; decide, by simp [multiwayCutDec, bitDecode_bitEncode, h]⟩

/-- Without terminals there is a single color and nothing is cut, so even the bound `0` is
accepted. -/
example : multiwayCutDec (bitEncode ((2, [(0, 1)], [], 0) : MultiwayCutInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], [], 0) : MultiwayCutInstance) := by unfold WellFormed; decide
  have hf : MultiwayCutFeasible ((2, [(0, 1)], [], 0) : MultiwayCutInstance) := by
    refine ⟨[0, 0], rfl, fun v hv => ?_, fun t ht => absurd ht (by simp), ?_⟩
    · change v < 2 at hv
      interval_cases v <;> decide
    · rintro ⟨cut, hs, hlen, hcut⟩
      rcases List.sublist_singleton.mp hs with rfl | rfl
      · simp at hlen
      · exact hcut (0, 1) (by simp) rfl
  simp [multiwayCutDec, bitDecode_bitEncode, hw, hf]

/-- A repeated terminal is malformed, and infeasible: it would need two colors. -/
example : ¬ WellFormed ((2, [], [0, 0], 0) : MultiwayCutInstance) ∧
    ¬ MultiwayCutFeasible ((2, [], [0, 0], 0) : MultiwayCutInstance) := by
  refine ⟨by unfold WellFormed; decide, fun ⟨assign, _, _, hterm, _⟩ => ?_⟩
  have h0 : assign.getD 0 0 = 0 := hterm 0 (by decide)
  have h1 : assign.getD 0 0 = 1 := hterm 1 (by decide)
  omega

/-- An edge listed in both directions is malformed, although the bound `2` covers both
entries. -/
example : MultiwayCutFeasible ((2, [(0, 1), (1, 0)], [0, 1], 2) : MultiwayCutInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], [0, 1], 2) : MultiwayCutInstance) := by
  refine ⟨⟨[0, 1], rfl, fun v hv => ?_, fun t ht => ?_, ?_⟩, by unfold WellFormed; decide⟩
  · change v < 2 at hv
    interval_cases v <;> decide
  · change t < 2 at ht
    interval_cases t <;> rfl
  · rintro ⟨cut, hs, hlen, -⟩
    have := hs.length_le
    simp only [List.length_cons, List.length_nil] at this hlen
    omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : multiwayCutDec [true] = false := by
  have h : bitDecode (α := MultiwayCutInstance) [true] = none := rfl
  simp [multiwayCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiwayCut
