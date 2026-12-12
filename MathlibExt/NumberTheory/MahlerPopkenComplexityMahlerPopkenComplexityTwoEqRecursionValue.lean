/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.MahlerPopkenComplexity.BinaryUpperBound
import MathlibExt.NumberTheory.MahlerPopkenComplexity.Recurrence

/-!
# Recursion for the binary Mahler–Popken complexity

For `n ≥ 3`, the binary (`2`-ary) Mahler–Popken complexity of `n` equals the minimum of the
sums over its nontrivial divisors and over its splits into two positive parts.

Statements from John M. Campbell, "A Binary Version of the
Mahler-Popken Complexity Function", *INTEGERS* 24 (2024),
Article A94 (<https://math.colgate.edu/~integers/y94/y94.pdf>).
-/

set_option autoImplicit false

public section

namespace MathlibExt.NumberTheory.MahlerPopkenComplexityWanted

/-- **Recursion for the binary Mahler–Popken complexity.** For every natural number $n \ge 3$,
the binary ($2$-ary) Mahler–Popken complexity $\lVert n \rVert_2$ equals the minimum of the sums
$\lVert d \rVert_2 + \lVert n/d \rVert_2$ over the divisors $d$ of $n$ with $d \ne 1$ and
$d \ne n$, and of the sums $\lVert \eta \rVert_2 + \lVert n - \eta \rVert_2$ over $0 < \eta < n$.
This is the recursion (9) for $m = 2$.

Source: John M. Campbell, "A Binary Version of the Mahler-Popken
Complexity Function", Proposition 1. -/
public theorem mahlerPopkenComplexity_two_eq_recursionValue
    (n : ℕ) (hn : 3 ≤ n) :
    mahlerPopkenComplexity 2 n = mahlerPopkenRecursionValue 2 n :=
  mahlerPopkenComplexity_eq_recursionValue_of_lt (by norm_num) (by omega)

end MathlibExt.NumberTheory.MahlerPopkenComplexityWanted
