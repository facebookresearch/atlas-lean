/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AntiFibonacci

namespace MetaMathlibExt

-- The initial block exercises the leading 1 of the period-doubling word.
example : antiFibonacciC 1 = 3 ∧ antiFibonacciC 2 = 9 ∧
    antiFibonacciA 1 = 1 ∧ antiFibonacciB 1 = 2 ∧
    antiFibonacciA 2 = 4 ∧ antiFibonacciB 2 = 5 := by
  simpa [show periodDoubling 0 = 1 by decide +kernel] using zaslavsky_antiFibonacci 0

-- An odd period-doubling index at which the letter is 0.
example : antiFibonacciC 11 = 53 ∧ antiFibonacciC 12 = 58 ∧
    antiFibonacciA 11 = 26 ∧ antiFibonacciB 11 = 27 ∧
    antiFibonacciA 12 = 28 ∧ antiFibonacciB 12 = 30 := by
  simpa [show periodDoubling 5 = 0 by decide +kernel] using zaslavsky_antiFibonacci 5

-- The next index has letter 1, so it is the other candidate that the mex skips.
example : antiFibonacciA 14 = 34 ∧ antiFibonacciB 14 = 35 ∧ antiFibonacciC 14 = 69 :=
  by decide +kernel

end MetaMathlibExt
