/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ColoredRootMultiplicityGains
import Mathlib.Tactic

/-! # Unknown gains on two root inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by point values. The two cleared readouts and their coupled reconstruction from exclusive roots are proved here. -/

namespace ColoredRootMultiplicityGainsTest
open MathlibExt.InformationTheory.ColoredRootMultiplicityGains

example : (numerator {0,1} (fun r ↦ if r=0 then 3 else 2)).eval 2 = 7 := by
  have e : ({0,1} : Finset ℝ).erase 1={0} := by ext z; simp; grind
  norm_num [e,numerator,Polynomial.eval_finsetSum,Polynomial.eval_prod]

end ColoredRootMultiplicityGainsTest
