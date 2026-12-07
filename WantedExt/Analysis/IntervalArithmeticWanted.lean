/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.RealIntervalArithmeticData

/-! # Wanted: interval arithmetic operations -/

@[expose] public section

namespace WantedExt.Analysis.IntervalArithmeticWanted

/-- **Interval arithmetic operations.** For nonempty, closed and bounded real intervals
`X = [a,b]` and `Y = [c,d]`, return intervals whose carriers are exactly the sets of all
pairwise sums, differences, products, and, when `0 ∉ Y`, quotients. Each carrier therefore
contains the corresponding real operation on every independent choice of `x ∈ X` and `y ∈ Y`.
The sum has endpoints `(a+c,b+d)`, the difference `(a-d,b-c)`, and the product the minimum
and maximum of `ac, ad, bc, bd`. When the entire denominator interval excludes zero,
the quotient is the pointwise product of `X` with `[1/d,1/c]`. Point intervals are included.

T. Hickey, Q. Ju and M. H. van Emden, *Interval arithmetic: from principles to implementation*,
Journal of the ACM 48(5):1038–1068, 2001: §2.1, Definitions 3–4; §2, Theorem 2;
§4, Theorem 5; and the bounded addition and subtraction formulas in §4.5.
https://doi.org/10.1145/502102.502106 -/
def_wanted realArithmetic (X Y : NonemptyInterval ℝ) : NonemptyInterval.RealArithmeticResult X Y

end WantedExt.Analysis.IntervalArithmeticWanted
