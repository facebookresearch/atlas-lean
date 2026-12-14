/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Lex.OpenBinScore

/-! Same count, smaller open load can save a bin at the next step. -/

namespace OpenBinScore.Tests

example : next 10 7 2 3 = (2,10) ∧ next 10 7 2 7 = (3,7) := by decide
example : next 0 0 0 0 = (1,0) := by decide

-- Outside the permitted load range, the radix code can identify different bin counts.
example : key 2 1 3 = key 2 2 0 := by decide

end OpenBinScore.Tests
