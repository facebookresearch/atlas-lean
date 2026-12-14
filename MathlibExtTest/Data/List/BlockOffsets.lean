/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.BlockOffsets

/-! The later of two equal block words has its own original start offset. -/

namespace List.WordTiling.TestsBlockOffsets

example : offset ([[4,1],[2],[4,1]] : List (List ℕ)) 2 = 3 := by decide
example : offset ([[4,1],[2],[4,1]] : List (List ℕ)) 3 = 5 := by decide

end List.WordTiling.TestsBlockOffsets
