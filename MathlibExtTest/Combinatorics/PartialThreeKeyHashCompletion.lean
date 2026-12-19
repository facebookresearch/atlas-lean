/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PartialThreeKeyHashCompletion
import Mathlib.Tactic

/-! # Completing partial three-key hash tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5, p. 75. Vadhan defines exact pairwise independent hash outputs and asks for seed-size lower bounds. This fixed partial multiset completion for three binary keys is derived here. -/

open MathlibExt.Combinatorics.PartialThreeKeyHashCompletion
namespace PartialThreeKeyHashCompletionTest
-- Taking all even-parity rows once makes every two columns independent although the
-- third bit is already fixed by the first two. Each pair outcome occurs exactly once.
example : balanced (fun a b c ↦ if xor (xor a b) c then 0 else 1) 1 := by
  unfold balanced; decide +kernel
end PartialThreeKeyHashCompletionTest
