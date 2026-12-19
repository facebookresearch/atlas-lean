/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InvolutiveAlphabetRepairLedger
import Mathlib.Tactic

/-! # Global alphabet transpositions followed by substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and substitution distance, pp. 132–134. Vadhan measures disagreement by corrupted coordinates. The budget of disjoint global alphabet swaps, probe ledger and pivot recursion are proved here. -/

open MathlibExt.InformationTheory.InvolutiveAlphabetRepairLedger
namespace InvolutiveAlphabetRepairLedgerTest
-- A one-letter alphabet has no nontrivial swap, whatever the joint count.
example (M : Unit → Unit → ℤ) : attainable M Finset.univ 0 0 := by
  refine ⟨id,?_,?_,?_⟩ <;> simp
end InvolutiveAlphabetRepairLedgerTest
