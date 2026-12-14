/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.RealOptimum

/-! The computed schedule, rather than just the optimal rational value, works over the reals. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsRealOptimum

example (ps : List (Period ℚ)) (ok : ∀ p ∈ ps, Good p) :
    Run true 0 (ps.map realPeriod) ((solve ps).2.map realAction) 0 ((solve ps).1 : ℝ) :=
  (real_optimal ps ok).1

end Cslib.Algorithms.Lean.LotSizing.TestsRealOptimum
