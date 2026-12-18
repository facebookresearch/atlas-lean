/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StaffScheduling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# STAFF SCHEDULING belongs to NP: consumer shapes

The membership theorem in the form stated for the problem, and the verifier it provides: a
yes-instance has a certificate within the length bound that the verifier accepts, and the verifier
accepts no certificate for an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.StaffScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.StaffScheduling

-- The theorem, in the form stated for the problem.
example : staffSchedulingDec ∈ Cslib.Complexity.NP := staffScheduling_mem_NP

/-- Two periods, the two one-period schedules, one worker needed in each period; `2` workers. -/
private abbrev cover : StaffSchedulingInstance := (2, 1, [[true, false], [false, true]], [1, 1], 2)

/-- One worker on each schedule covers both periods. -/
private theorem cover_yes : staffSchedulingDec (bitEncode cover) = true := by
  have hw : WellFormed cover := by unfold WellFormed; decide
  have hf : StaffSchedulingFeasible cover := by
    refine ⟨fun _ => 1, by decide, fun j hj => ?_⟩
    change j < 2 at hj
    interval_cases j <;> decide
  simp [staffSchedulingDec, bitDecode_bitEncode, hw, hf]

-- The verifier given by membership accepts some certificate for `cover` within its length bound.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), ∃ w : List Bool,
    w.length ≤ p.eval (bitEncode cover).length ∧ R (bitEncode cover, w) = true := by
  obtain ⟨p, R, -, h⟩ := staffScheduling_mem_NP
  exact ⟨p, R, (h _).1 cover_yes⟩

-- A lone continuation bit decodes to no instance, so the verifier accepts no certificate for it.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, -, h⟩ := staffScheduling_mem_NP
  refine ⟨p, R, fun w hw => ?_⟩
  have hd : bitDecode (α := StaffSchedulingInstance) [true] = none := rfl
  have hn : staffSchedulingDec [true] = false := by simp [staffSchedulingDec, hd]
  by_contra hR
  have := (h [true]).2 ⟨w, hw, by simpa using hR⟩
  simp [hn] at this

end CSLibExtTest.Complexity.NPComplete.StaffScheduling
