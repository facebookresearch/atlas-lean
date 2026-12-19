/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ShiftedWordAgreementMoments
import Mathlib.Tactic
import Mathlib.Algebra.Group.Fin.Basic

/-! # Moments of translated word agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133; §3.5.4, second-moment expansion, pp. 68–69. Vadhan defines Hamming distance at aligned coordinates. Here the correspondence is a random translation; the product-of-lags formula is not an optimization over arbitrary permutations. -/

open MathlibExt.InformationTheory.ShiftedWordAgreementMoments Finset
namespace ShiftedWordAgreementMomentsTest
-- Alternating signs on a two-cycle agree completely at shift zero and disagree at shift one.
private def bit (i : Fin 2) : Bool := decide (i=0)
example : (#{i : Fin 2 | bit i ≠ bit (i+0)})=0 ∧ (#{i : Fin 2 | bit i ≠ bit (i+1)})=2 := by
  decide +kernel
example : score (fun i : Fin 2 ↦ if bit i then 1 else -1)
    (fun i ↦ if bit i then 1 else -1) 1= -2 := by
  rw [bits]; norm_num [show (#{i : Fin 2 | bit i ≠ bit (i+1)})=2 by decide +kernel]
end ShiftedWordAgreementMomentsTest
