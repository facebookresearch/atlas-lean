/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.FactorEnds

/-! End coordinates round-trip on the original list without distinguishing values by equality. -/

namespace List.TestsFactorEnds

example : factorEnds 9 [[7,7],[3],[7,7]] = [11,12,14] := by decide
example : splitAtEnds [7,7,3,7,7] 9 [11,12,14] = [[7,7],[3],[7,7]] := by decide

end List.TestsFactorEnds
