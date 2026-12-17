/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.HaiMurphyLatchState
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.HaiMurphyLatchStateWanted

namespace DomainsTest.Biology.Physiology.HaiMurphyLatchState

#check @latchStateModel

-- With all rates zero, every head held in state A is a solution on the whole line, so the
-- predicate is satisfiable.
example : (latchStateModel 0 0 0 0 0 0 0 rfl rfl Set.univ).1
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  rw [(latchStateModel 0 0 0 0 0 0 0 rfl rfl Set.univ).2]
  intro t _
  refine ⟨zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    simpa using hasDerivWithinAt_const t Set.univ _

end DomainsTest.Biology.Physiology.HaiMurphyLatchState
