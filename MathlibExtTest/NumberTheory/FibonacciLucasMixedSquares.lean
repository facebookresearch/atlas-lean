/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FibonacciLucasMixedSquares

open MetaMathlibExt

-- The repeated Fibonacci value 1 gives two distinct index pairs.
example : Nat.fib 2 = lucasNumber 1 ^ 2 := (fib_eq_lucasNumber_sq_iff 2 1).mpr (by decide)

-- Unlike the preceding classification, the other direction has a nonunit solution.
example : lucasNumber 3 = Nat.fib 3 ^ 2 := (lucasNumber_eq_fib_sq_iff 3 3).mpr (by decide)
