/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleDeletionRunFibers
import Mathlib.Tactic

/-! # Equal observations after a single deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan considers substitutions at known positions via Hamming disagreement. The shortening channel, run fibers and ambiguity counts here concern deletions instead. -/

open MathlibExt.InformationTheory.SingleDeletionRunFibers Finset
namespace SingleDeletionRunFibersTest
-- Removing a letter of 00100 has three distinct observations. Removing either zero from
-- one run gives the same trace, but removing a zero from a different run does not.
private def w : Fin 5 → Bool := ![false,false,true,false,false]
example : trace w 0 = trace w 1 ∧ trace w 1 ≠ trace w 3 ∧ (seen w 4).card = 3 := by decide +kernel
end SingleDeletionRunFibersTest
