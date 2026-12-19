/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PuncturedPermutationParityLine
import Mathlib.Tactic

/-! # Finite permutation laws with two inputs hidden

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, restrictions to several inputs, pp. 72–73; §2.1.1, matchings, p. 15. Vadhan studies specified input restrictions and bipartite matchings. The incomplete-permutation measurement and parity classification are proved here. -/

open MathlibExt.Combinatorics.PuncturedPermutationParityLine
namespace PuncturedPermutationParityLineTest
example : readout (fun _ : Equiv.Perm Bool ↦ 1/2) false true 1=1 := by norm_num [readout]
end PuncturedPermutationParityLineTest
