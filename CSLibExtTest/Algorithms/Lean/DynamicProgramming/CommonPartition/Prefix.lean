/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Prefix

/-! Different orders of the same equal-valued occurrences read the same prefix. -/

namespace Cslib.Algorithms.Lean.CommonPartition.TestsPrefix

example : pieces [[2],[2],[3]] [1,0] = pieces [[2],[2],[3]] [0,1] := by decide

end Cslib.Algorithms.Lean.CommonPartition.TestsPrefix
