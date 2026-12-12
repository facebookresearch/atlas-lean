/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DoubleVetoAffineAddressSpike
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! # The distinguished address after two vetoed evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan constructs pairwise-independent affine maps. The two vetoes, conditional spike counts and reconstruction are proved here. -/

namespace DoubleVetoAffineAddressSpikeTest
open MathlibExt.Combinatorics.DoubleVetoAffineAddressSpike

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
example : survivors (0 : ZMod 5) 1 1 3 2 0=4 ∧ survivors (0 : ZMod 5) 1 1 3 2 1=3 := by decide
end DoubleVetoAffineAddressSpikeTest
