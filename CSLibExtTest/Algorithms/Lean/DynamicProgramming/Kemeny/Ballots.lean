/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Ballots

/-! A reversed pair costs the number of voters who oppose it, including repeated ballots. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsBallots

example : let v := [[0,1],[0,1],[1,0]]
    penalty v 0 1 = 1 ∧ penalty v 1 0 = 2 := by decide

end Cslib.Algorithms.Lean.Kemeny.TestsBallots
