/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CentipedePureNash

namespace MathlibExtTest.GameTheory.CentipedePureNash

open MathlibExt.GameTheory.CentipedePureNash

private def takeFirst : Fin 48 → Bool := fun x => decide (x = 0)
private def takeSecond : Fin 48 → Bool := fun x => decide (x = 1)
private def lastOnly {n : ℕ} : Fin n → Bool := fun x => decide (x.val + 1 = n)

-- Check the split formula at both parities, not just the opening and terminal outcomes.
example (k : ℕ) : (4 + 2 * k + 4) / 2 = k + 4 ∧ (4 + 2 * k) - (k + 4) = k ∧
    (5 + 2 * k + 4) / 2 = k + 4 ∧ (5 + 2 * k) - (k + 4) = k + 1 := by omega

-- Actual play all the way to the two last decision nodes, or past both of them to the split.
example : play 48 0 lastOnly lastOnly = (51, 47) ∧
    play 48 0 (fun _ => false) lastOnly = (48, 51) ∧
    play 48 0 (fun _ => false) (fun _ => false) = (50, 50) := by decide

-- Both first opportunities are takes. Everything else can be pass: Nash does not imply
-- sequential optimality. From the off-path tail at pot 6, II could get 51 rather than 50.
example : IsPureNash takeFirst takeFirst ∧
    (play 47 1 (Fin.tail takeFirst) (Fin.tail takeFirst)).2 <
      (play 47 1 (Fin.tail takeFirst) lastOnly).2 := by
  exact ⟨(isPureNash_iff ..).mpr ⟨rfl, rfl⟩, by decide⟩

-- The same opening take is not enough if II would pass at five dollars: I can pass once,
-- then take at six. This checks a genuine full-plan deviation against II's fixed plan.
example : play 48 0 takeFirst (fun _ => false) = (4, 0) ∧
    play 48 0 takeSecond (fun _ => false) = (5, 1) ∧ ¬ IsPureNash takeFirst (fun _ => false) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact (by decide : ¬ (5 : ℕ) ≤ 4) (h.1 takeSecond)

end MathlibExtTest.GameTheory.CentipedePureNash
