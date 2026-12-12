/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NextActiveScanEdgeMasses
import Mathlib.Tactic

/-! # First available sites in an ordered directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, finite dictionary membership, pp. 66–67. Vadhan models dictionary membership at hash addresses. The ordered scan and its joint activation inversion are proved here. -/

open MathlibExt.Combinatorics.NextActiveScanEdgeMasses
namespace NextActiveScanEdgeMassesTest
example : hit {1,3} 2 3=true ∧ hit {1,3} 1 3=false := by decide
end NextActiveScanEdgeMassesTest
