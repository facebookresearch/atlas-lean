/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.LadderShift

open HalfLadder Function
noncomputable section

-- Prescribe a lifetime, not just a nontrivial element: after n shifts the class still
-- winds seven times in the first square, and exactly one further shift kills it.
example (n : ℕ) : ∃ q : FundamentalGroup carrier origin,
    (lower 1)^[n] q ≠ 1 ∧ (lower 1)^[n+1] q = 1 := by
  obtain ⟨j, w, hw, hk⟩ := first_square
  let seven : Multiplicative ℤ := Multiplicative.ofAdd 7
  have nontriv : j seven ≠ 1 := fun e ↦ (by decide : (7 : ℤ) ≠ 0)
    (congrArg Multiplicative.toAdd (hw.injective (e.trans j.map_one.symm)))
  refine ⟨upper n (j seven), ?_, ?_⟩
  · rwa [lower_iterate, split_all n (j seven)]
  · rw [Function.iterate_succ_apply', lower_iterate, split_all n (j seven), hk]

end
