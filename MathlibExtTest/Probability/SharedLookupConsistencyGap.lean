/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedLookupConsistencyGap
import Mathlib.Tactic

/-! # Consistency signal of shared table evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.4.2, Construction 7.23, pp. 233–234; §6.1.1, Definition 6.2, p. 169. Vadhan repeatedly evaluates a fixed function on seed restrictions. This information-theoretic calculation averages over the function and conditions on the addresses; it does not analyze computational hardness of a fixed function. -/

open MathlibExt.Probability.SharedLookupConsistencyGap
namespace SharedLookupConsistencyGapTest
-- Reading one key twice yields two possible words, not four independent answer words.
example : (words (fun _ : Bool ↦ ())).card=2 := by decide +kernel
end SharedLookupConsistencyGapTest
