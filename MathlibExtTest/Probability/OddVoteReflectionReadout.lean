/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddVoteReflectionReadout
import Mathlib.Tactic

/-! # Information in a sequence of odd-batch majority reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority under independent repetitions, pp. 22–23; §6.1.2, mixtures of sources, pp. 173–174. Vadhan uses majority on independent repetitions and describes mixtures. The reflection-imbalance inversion for a shared hidden batch bias is proved here. -/

open MathlibExt.Probability.OddVoteReflectionReadout
namespace OddVoteReflectionReadoutTest
-- For a fair coin a three-vote batch has a fair majority.
example : vote (1/2) 1=1/2 := by norm_num [vote,Nat.choose]
-- Changing a symmetric pair's mass can leave the entire sequence unchanged.
example (p : Fin 1 → ℝ) (hi : ∀ i, 1/2 < p i) (k : ℕ) :
    (∑ i, ((1/2:ℝ)*vote (p i) k+1/2*vote (1-p i) k))=1/2 := by
  have e := (identify 1 p hi (fun _ _ _ ↦ Subsingleton.elim ..) (fun _ ↦ 1/2)
    (fun _ ↦ 1/2) (fun _ ↦ 0) (fun _ ↦ 0) 0 1 (by norm_num)).2 (by simp) k
  simpa using e

end OddVoteReflectionReadoutTest
