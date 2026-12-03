/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The 2-complexity of even positive integers

Statements from Pengcheng Zhang, "The 2-Complexity of Even
Positive Integers", *INTEGERS* 24 (2024), Article A109
(<https://math.colgate.edu/~integers/vol24.html>).

The paper's `l`-complexity `‖n‖_l` (for `l > 1` and `n` a
positive multiple of `l`) is the least number of copies of
`l` in an expression for `n` using addition, multiplication
and parentheses; here `CanBuild l k n` says `n` is obtained
from `k` copies of `l`, and `complexityL l n` is the least
such `k` (`0` when `n` is not obtainable, e.g. `l ∤ n`).
Logarithms are real (`Real.logb`). The extracted statements
flatten superscripts (`2m` for `2^m`, `lm` for `l^m`,
`6r` for `6^r`); the readings used here
were all verified by exhaustive BFS over expressions with
at most 14 copies of `2` (values up to `2^14`), 9 copies of
`3`, and 8 copies of `4`, which confirms every statement
below on that grid.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.TwoComplexityLowerBound
public import MathlibExt.NumberTheory.TwoComplexitySum
public import MathlibExt.NumberTheory.TwoComplexityComplexityLDecomp
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddOneIff
public import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
public import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
public import MathlibExt.NumberTheory.TwoComplexityLogbTwoBounds
public import MathlibExt.NumberTheory.TwoComplexityTenPowFive
public import MathlibExt.NumberTheory.TwoComplexityBinaryExclusions

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

/-- **Logarithmic bounds for the $l$-complexity.** Write $\|n\|_l$ for the $l$-complexity of
$n$. Let $l > 1$ be a natural number and let $n$ be a positive multiple of $l$. Then
$\log_l n \le \|n\|_l \le l \log_l n - 1$, where $\log_l$ is the real logarithm to base $l$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 1. -/
theorem_wanted logb_le_complexityL_le (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    Real.logb l n ≤ (complexityL l n : ℝ) ∧
      (complexityL l n : ℝ) ≤ l * Real.logb l n - 1

/-- **Bounds for the 2-complexity of $2^m \cdot 6^r$ when $8 \le r \le 9$.** Write $\|n\|_2$ for
the $2$-complexity of $n$. For all natural numbers $m$ and $r$ with $8 \le r \le 9$, one has
$m + 3r - 1 \le \|2^m \cdot 6^r\|_2 \le m + 3r$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 5 and Theorem 2. -/
theorem_wanted complexityL_two_pow_mul_six_pow_bounds
    (m r : ℕ) (hr1 : 8 ≤ r) (hr2 : r ≤ 9) :
    m + 3 * r - 1 ≤ complexityL 2 (2 ^ m * 6 ^ r) ∧
      complexityL 2 (2 ^ m * 6 ^ r) ≤ m + 3 * r

end MathlibExt.NumberTheory.TwoComplexityWanted
