/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPAuxiliarySums
import Mathlib.Tactic.NormNum

namespace MathlibExt.NumberTheory.LeonardoPWanted

-- The zero residue class includes F_p(0)=0.
example : seqAZ 2 0 = 0 := by
  simpa using seqAZ_eq_sum_fibonacciP 2 0 0 (by decide) (by decide)

-- A nonzero residue class begins with one.
example : seqAZ 3 2 = 1 := by
  have h := seqAZ_eq_sum_fibonacciP 3 2 0 (by decide) (by decide)
  convert h using 1; decide +kernel

-- A later stride contains three terms with values0,1,2.
example : seqAZ 2 4 = 3 := by
  have h := seqAZ_eq_sum_fibonacciP 2 0 2 (by decide) (by decide)
  convert h using 1; decide +kernel

#print axioms seqAZ_eq_sum_fibonacciP

end MathlibExt.NumberTheory.LeonardoPWanted
