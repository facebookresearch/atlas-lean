/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairwiseTableAtomCertificate
import Mathlib.Tactic

/-! # Maximum atoms of pairwise independent tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.5(2)–(3), p. 75. Vadhan asks for the cardinality bound for a uniform hash family. The weighted atom inequality, agreement-moment proof and equality classification are derived here. -/

open MathlibExt.Probability.PairwiseTableAtomCertificate Finset
namespace PairwiseTableAtomCertificateTest
-- For independent bits and their xor, the all-zero row has mass 1/4. Every other row
-- agrees with the target exactly once. The shifted score is four or zero, respectively.
private def H (s : Bool × Bool) : Fin 3 → Bool := ![s.1,s.2,xor s.1 s.2]
example : ∀ s : Bool × Bool, (1 + ∑ i, score 2 H (fun _ ↦ false) s i) =
    if s=(false,false) then 4 else 0 := by
  rintro ⟨b,c⟩; cases b <;> cases c <;> norm_num [score,H,Fin.sum_univ_succ]
end PairwiseTableAtomCertificateTest
