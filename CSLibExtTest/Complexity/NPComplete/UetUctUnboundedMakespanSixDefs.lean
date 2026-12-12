/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixDefs

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.UetUctScheduling (UetUctSchedulingInstance Arc
  UetUctSchedulingFeasible)

/-- A chain `0 → 1 → ⋯ → n - 1` of `n` unit tasks on `n` processors, with bound `6`. -/
private abbrev chain (n : ℕ) : UetUctSchedulingInstance :=
  (n, List.replicate n 1, (List.range (n - 1)).map fun k => (k, k + 1), 6)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UetUctSchedulingInstance) :
    uetUctUnboundedMakespanSixDec (bitEncode i) = true ↔
      WellFormed i ∧ UetUctSchedulingFeasible i := by
  simp [uetUctUnboundedMakespanSixDec, bitDecode_bitEncode]

/-- A chain is acyclic: every arc goes from a task to the next one. -/
private theorem chain_acyclic (n : ℕ) (j : Fin (chain n).2.1.length) :
    ¬ Relation.TransGen (Arc (chain n)) j j := by
  have harc : ∀ a b, Arc (chain n) a b → (a : ℕ) < b := by
    intro a b h
    unfold Arc at h
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h
    omega
  have htrans : ∀ a b, Relation.TransGen (Arc (chain n)) a b → (a : ℕ) < b := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ih.trans (harc _ _ h)
  exact fun h => lt_irrefl _ (htrans j j h)

/-- The chains of `2` and `7` tasks are well formed: as many processors as tasks, bound `6`. -/
private theorem chain_wellFormed (n : ℕ) (hn : n = 2 ∨ n = 7) : WellFormed (chain n) := by
  rcases hn with rfl | rfl <;>
  · refine ⟨⟨by decide, by decide, by decide, chain_acyclic _⟩, by decide, rfl⟩

/-- Two chained tasks on one processor finish by time `2`. -/
private theorem chain_two_feasible : UetUctSchedulingFeasible (chain 2) :=
  ⟨fun j => j.1, fun _ => ⟨0, by decide⟩, by decide, by unfold Arc; decide,
    by unfold Arc; decide, by decide⟩

/-- Each arc delays its head by at least a unit, so the last of `7` chained tasks starts at time
`6` or later and misses the bound. -/
private theorem chain_seven_infeasible : ¬ UetUctSchedulingFeasible (chain 7) := by
  rintro ⟨S, P, -, hsame, hdiff, hd⟩
  have step : ∀ k : ℕ, (hk : k + 1 < 7) →
      S ⟨k, by simp; omega⟩ + 1 ≤ S ⟨k + 1, by simp; omega⟩ := by
    intro k hk
    have ha : Arc (chain 7) ⟨k, by simp; omega⟩ ⟨k + 1, by simp; omega⟩ := by
      unfold Arc; simp only [List.mem_map, List.mem_range]; exact ⟨k, by omega, rfl⟩
    by_cases hp : P ⟨k, by simp; omega⟩ = P ⟨k + 1, by simp; omega⟩
    · exact hsame _ _ ha hp
    · have := hdiff _ _ ha hp
      omega
  have := hd ⟨6, by decide⟩
  change S _ + 1 ≤ 6 at this
  have : S ⟨0, by decide⟩ + 1 ≤ S ⟨1, by decide⟩ := step 0 (by omega)
  have : S ⟨1, by decide⟩ + 1 ≤ S ⟨2, by decide⟩ := step 1 (by omega)
  have : S ⟨2, by decide⟩ + 1 ≤ S ⟨3, by decide⟩ := step 2 (by omega)
  have : S ⟨3, by decide⟩ + 1 ≤ S ⟨4, by decide⟩ := step 3 (by omega)
  have : S ⟨4, by decide⟩ + 1 ≤ S ⟨5, by decide⟩ := step 4 (by omega)
  have : S ⟨5, by decide⟩ + 1 ≤ S ⟨6, by decide⟩ := step 5 (by omega)
  omega

/-- The decision problem accepts the encoding of the two-task chain. -/
example : uetUctUnboundedMakespanSixDec (bitEncode (chain 2)) = true := by
  simp [uetUctUnboundedMakespanSixDec, bitDecode_bitEncode, chain_wellFormed 2 (by decide),
    chain_two_feasible]

/-- It rejects the encoding of the well-formed seven-task chain. -/
example : WellFormed (chain 7) ∧ uetUctUnboundedMakespanSixDec (bitEncode (chain 7)) = false :=
  ⟨chain_wellFormed 7 (by decide), by
    simp [uetUctUnboundedMakespanSixDec, bitDecode_bitEncode, chain_seven_infeasible]⟩

/-- Malformed but feasible: the bound must be exactly `6`; with bound `7` the two-task chain still
has a schedule, but the decision problem rejects it. -/
example : UetUctSchedulingFeasible (2, [1, 1], [(0, 1)], 7) ∧
    uetUctUnboundedMakespanSixDec
      (bitEncode ((2, [1, 1], [(0, 1)], 7) : UetUctSchedulingInstance)) = false := by
  have hw : ¬ WellFormed ((2, [1, 1], [(0, 1)], 7) : UetUctSchedulingInstance) :=
    fun h => absurd h.2.2 (by decide)
  refine ⟨⟨fun j => j.1, fun _ => ⟨0, by decide⟩, by decide, by unfold Arc; decide,
    by unfold Arc; decide, by decide⟩, ?_⟩
  simp [uetUctUnboundedMakespanSixDec, bitDecode_bitEncode, hw]

/-- Malformed: fewer processors than tasks, though one processor runs both tasks in time. -/
example : UetUctSchedulingFeasible (1, [1, 1], [], 6) ∧
    ¬ WellFormed ((1, [1, 1], [], 6) : UetUctSchedulingInstance) :=
  ⟨⟨fun j => j.1, fun _ => ⟨0, by decide⟩, by decide, by unfold Arc; decide,
    by unfold Arc; decide, by decide⟩, fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : uetUctUnboundedMakespanSixDec [true] = false := by
  have h : bitDecode (α := UetUctSchedulingInstance) [true] = none := rfl
  simp [uetUctUnboundedMakespanSixDec, h]

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
