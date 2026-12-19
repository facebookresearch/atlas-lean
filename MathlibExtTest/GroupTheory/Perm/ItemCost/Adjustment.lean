/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.ItemCost.Adjustment

/-! The fixed-point adjustment is signed, not truncated at zero. -/

namespace Equiv.Perm.ItemCost.TestsAdjustment

example : adjust 1 1 10 = -10 ∧ adjust 1 4 10 = 15 := by decide
example : block (fun x : ℕ => x) 1 {10} = 0 := block_singleton ..

end Equiv.Perm.ItemCost.TestsAdjustment
