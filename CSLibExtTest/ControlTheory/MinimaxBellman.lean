/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.MinimaxBellman

namespace ControlTheory

private def idleGame : Cslib.FLTS Unit (Bool × Bool) := ⟨fun _ _ ↦ ()⟩
private def matchingCost (_ : ℕ) (_ : Unit) (u w : Bool) : ℕ := if u = w then 1 else 0

-- If the responder sees the chosen bit, it can always match it.
example : robustBellmanValue idleGame matchingCost (fun _ ↦ 0) 3 () 1 = 1 := by
  obtain ⟨c, r, upper, lower⟩ := exists_robustBellman_policies idleGame matchingCost (fun _ ↦ 0)
  apply Nat.le_antisymm
  · have h := lower (fun _ _ _ ↦ false) 3 () 1
    refine h.trans ?_
    change (if false = r 3 1 () false then 1 else 0) + 0 ≤ 1
    split
    · exact le_rfl
    · exact Nat.zero_le _
  · simpa [positionalGameCost, matchingCost] using upper (fun _ _ _ u ↦ u) 3 () 1

-- Two steps from absolute time three accumulate costs 3 and 4, then terminal cost 7.
example : robustBellmanValue idleGame (fun t _ _ _ ↦ t) (fun _ ↦ 7) 3 () 2 = 14 := by
  obtain ⟨_, _, upper, lower⟩ :=
    exists_robustBellman_policies idleGame (fun t _ _ _ ↦ t) (fun _ ↦ 7)
  exact Nat.le_antisymm (lower (fun _ _ _ ↦ false) 3 () 2) (upper (fun _ _ _ _ ↦ false) 3 () 2)

example : robustBellmanValue idleGame matchingCost (fun _ ↦ 7) 3 () 0 = 7 := by simp

end ControlTheory
