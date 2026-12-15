/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexNumbering
import Mathlib.Data.List.FinRange

/-!
# Wire positions after removing one layer representative

A layer lists wire positions in ascending order with the second switched wire omitted.
A retained wire's rank stays the same below the deleted position and drops by one above it.
This ordinal is independent of which transitions will be selected in the Eulerian circuit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- Remove a wire position from an increasing list. -/
def retainedWires {q : ℕ} (missing : Fin q) : List (Fin q) :=
  (List.finRange q).filter (fun w => decide (w ≠ missing))

/-- The rank among the retained wires. The caller uses only retained positions. -/
def retainedWireRank (missing wire : ℕ) : ℕ := if wire < missing then wire else wire - 1

open Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

/-- The retained list always contains a wire other than the deleted position. -/
theorem mem_retainedWires {q : ℕ} (missing wire : Fin q) :
    wire ∈ retainedWires missing ↔ wire ≠ missing := by
  simp [retainedWires]

/-- The ordinal formula agrees with the canonical list of retained wires. -/
theorem idxOf_retainedWires {q : ℕ} (missing wire : Fin q) (h : wire ≠ missing) :
    (retainedWires missing).idxOf wire = retainedWireRank missing.val wire.val := by
  unfold retainedWires
  rw [idxOf_filter_eq_prefix _ _ wire (List.mem_finRange wire) (by simp [h]), List.idxOf_finRange]
  let pre := (List.finRange q).take wire.val
  have hPreLen : pre.length = wire.val := by
    simp [pre]
  have hMiss : missing ∈ pre ↔ missing.val < wire.val := by
    change missing ∈ (List.finRange q).take wire.val ↔ _
    rw [List.mem_take_iff_idxOf_lt (List.mem_finRange missing), List.idxOf_finRange]
  by_cases hd : wire.val < missing.val
  · have hm : missing ∉ pre := fun hm => (Nat.not_lt_of_ge hd.le) (hMiss.mp hm)
    have hf : pre.filter (fun w => decide (w ≠ missing)) = pre := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (fun h => hm (h ▸ hx))
    change (pre.filter (fun w => decide (w ≠ missing))).length = _
    rw [hf, hPreLen, retainedWireRank, ite_eq_left hd]
  · have hne : missing.val ≠ wire.val := fun e => h (Fin.ext e.symm)
    have hMem : missing ∈ pre := hMiss.mpr (by omega)
    have hnd : pre.Nodup := (List.nodup_finRange q).sublist (List.take_sublist _ _)
    have hFiltered : (pre.filter (fun w => decide (w ≠ missing))).toFinset =
        pre.toFinset.erase missing := by
      ext w
      simp [and_comm]
    have hnd' : (pre.filter (fun w => decide (w ≠ missing))).Nodup := hnd.filter _
    change (pre.filter (fun w => decide (w ≠ missing))).length = _
    rw [← List.toFinset_card_of_nodup hnd', hFiltered,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr hMem), List.toFinset_card_of_nodup hnd,
      hPreLen, retainedWireRank, ite_eq_right hd]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
