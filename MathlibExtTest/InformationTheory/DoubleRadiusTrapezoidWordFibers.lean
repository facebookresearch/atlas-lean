/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleRadiusTrapezoidWordFibers
import Mathlib.Tactic

/-! # Two-radius trapezoid defects of evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial evaluations over finite fields. The real coefficient-level window-defect inverse is derived here. -/

namespace DoubleRadiusTrapezoidWordFibersTest
open MathlibExt.InformationTheory.DoubleRadiusTrapezoidWordFibers

example : defect 4 (fun i ↦ if i=4 then 24 else 0) 1 1 0=4/5 := by
  norm_num [defect,Finset.sum_range_succ]

end DoubleRadiusTrapezoidWordFibersTest
