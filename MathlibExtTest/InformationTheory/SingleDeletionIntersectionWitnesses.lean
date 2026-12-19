/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleDeletionIntersectionWitnesses
import Mathlib.Tactic

/-! # Endpoint witnesses for the intersection of single-deletion balls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, noisy reports and combinatorial decoding, pp. 132–134. Vadhan uses common received words to describe decoding ambiguity for substitutions. The deletion channel and the two canonical witnesses are proved here. -/

open MathlibExt.InformationTheory.SingleDeletionIntersectionWitnesses
namespace SingleDeletionIntersectionWitnessesTest
-- Dropping either repeated leading letter gives the same shortened word.
example : shortened 2 (fun k ↦ decide (2 ≤ k)) 0=shortened 2 (fun k ↦ decide (2 ≤ k)) 1 := by
  funext k; fin_cases k <;> decide
end SingleDeletionIntersectionWitnessesTest
