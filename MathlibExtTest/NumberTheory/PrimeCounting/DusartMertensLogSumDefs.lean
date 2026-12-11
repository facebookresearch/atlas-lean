/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.DusartMertensLogSumDefs

namespace DusartMertensLogSumDefsTest

open scoped BigOperators

/-- The constant is the limit of `∑_{p ≤ n} log p / p - log n` over natural numbers `n`. -/
example : MetaMathlibExt.mertensConstant =
    Filter.limUnder Filter.atTop (fun n : ℕ =>
      (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
        Real.log p / (p : ℝ)) - Real.log n) :=
  rfl

end DusartMertensLogSumDefsTest
