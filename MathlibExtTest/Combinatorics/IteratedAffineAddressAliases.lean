/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IteratedAffineAddressAliases
import Mathlib.Tactic

/-! # Repeated application of one affine address seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23, pp. 64–65. Vadhan samples affine maps of a field. The repeated-map observation and its coefficient fibers are proved here. -/

namespace IteratedAffineAddressAliasesTest
open MathlibExt.Combinatorics.IteratedAffineAddressAliases
example : addr (2:ℚ) 1 3 3 = 31 := by norm_num [addr]
end IteratedAffineAddressAliasesTest
