/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Interval.OutwardGrid
meta import MathlibExt.Order.Interval.OutwardGrid

/-! The open intervals between distinct sorted entries are independent of repetitions. -/

namespace AxisRectangle.TestsOutwardGrid

private def check : IO Unit := do
  unless ({2,1,2,4} : Finset ℚ).consecutiveGaps == [(1,2),(2,4)] &&
      (∅ : Finset ℚ).consecutiveGaps.isEmpty do throw (IO.userError "sorted gap list")
#eval check

end AxisRectangle.TestsOutwardGrid
