/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AnonymousAffineAddressPairs
import Mathlib.Tactic

/-! # Anonymous paired affine address reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan evaluates single affine maps on a finite field. The unordered two-seed reports, their separation and their correction threshold are proved here. -/

namespace AnonymousAffineAddressPairsTest
open MathlibExt.Combinatorics.AnonymousAffineAddressPairs
example : same ((3:ℚ),7) (7,3) ∧ ¬same ((3:ℚ),3) (7,3) := by norm_num [same]
end AnonymousAffineAddressPairsTest
