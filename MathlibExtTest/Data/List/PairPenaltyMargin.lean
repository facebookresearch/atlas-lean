/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.PairPenaltyMargin

/-! The baseline is invariant but a reversed orientation can add a positive margin. -/

namespace List.PairPenalty.TestsPairPenaltyMargin

example : let p := fun x y : ℕ => if x<y then 2 else 5
    floorCost p [2,1,0] = 6 ∧ regret p [2,1,0] = 9 := by decide

end List.PairPenalty.TestsPairPenaltyMargin
