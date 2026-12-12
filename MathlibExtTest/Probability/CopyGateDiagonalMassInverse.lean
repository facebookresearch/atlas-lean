/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CopyGateDiagonalMassInverse
import Mathlib.Tactic

/-! # Copy-gate inference after suppressing unequal pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent sampling, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan uses independent finite observations and finite probability masses. The copy gate and its agreement-only inverse are proved here. -/

open MathlibExt.Probability.CopyGateDiagonalMassInverse
namespace CopyGateDiagonalMassInverseTest
example : agree (1/3) (1/2)=1/3 := by norm_num [agree]
end CopyGateDiagonalMassInverseTest
