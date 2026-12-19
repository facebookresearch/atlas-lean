/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SymmetricOverlapOutputIid
import Mathlib.Tactic

/-! # Independence of symmetric overlapping source labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, independent-bit sources and Definitions 6.1–6.2, pp. 168–169; §6.1.2, Definition 6.7, p. 171. Vadhan discusses extracting from independent inputs and defines collision probability. Adjacent labels here reuse a symbol, and the equivalence requires the pair rule to be symmetric. -/

open MathlibExt.Probability.SymmetricOverlapOutputIid
namespace SymmetricOverlapOutputIidTest
-- Starting from a fixed bit, output the XOR with the next independent fair bit at
-- each edge. The specified two-label word has the same mass from either initial state.
example (x : Bool) : conditional (fun _ ↦ 1/2) Bool.xor [true,false] x=1/4 := by
  cases x <;> norm_num [conditional,Fintype.sum_bool]
end SymmetricOverlapOutputIidTest
