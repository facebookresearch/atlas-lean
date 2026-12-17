/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Walks in tiled rectangles and higher-order Fibonacci convolutions

Statements from Jan Sedlák and Antonín Slavík, "Walks in Tiled
Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers",
*Journal of Integer Sequences* 29 (2026), Article 26.3.7
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Slavik/slavik4.html>).

Sequences are integer-indexed and valued in `ℚ`.  For `m ≥ 1`, an
`m`-step Fibonacci recurrence means
`F n = F (n-1) + ⋯ + F (n-m)` for every integer `n`.  The standard
sequence also has `F 0 = ⋯ = F (m-2) = 0` and `F (m-1) = 1`.

The weighted sums `S` and `S₂` allow an integer upper limit; a
negative upper limit gives the empty sum.  This is the convention
needed at `n = 0` in Theorem 3.

Theorem 4 is stated for `n ≥ 2*m - 2`.  The printed theorem says
all `n ≥ 0`, but its derivation substitutes `n - 2*m + 2` into a
formula for `w` at a nonnegative index.  Under the empty-sum
convention the unrestricted displayed formula already fails at
`(m, n) = (2, 0)`: the self-convolution is `0`, while the formula
gives `9 / 16`.  The restricted range is therefore recorded
explicitly here and in the source-audit table.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalks
public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksEvenFibWalkCountEvenLengthEqOddAddFib
public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksOddLengthHalf
public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksFibWalkCountsEvenLengthEq
public import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksSelfConvolution

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

end MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted
