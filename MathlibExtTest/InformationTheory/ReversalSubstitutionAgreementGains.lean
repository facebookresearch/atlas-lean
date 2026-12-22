/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReversalSubstitutionAgreementGains
import Mathlib.Tactic

/-! # Reversal gains for words with substitution noise

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, common reports and substitution errors, pp. 132–134. Vadhan measures coordinate disagreements and uses common received words. The one-sided block reversal and its signed two-endpoint recurrence are proved here. -/

open MathlibExt.InformationTheory.ReversalSubstitutionAgreementGains
namespace ReversalSubstitutionAgreementGainsTest
-- Reversing the two unequal bits of 01 corrects both positions against 10.
example : gain (fun i ↦ decide (i=1)) (fun i ↦ decide (i=0)) 0 2=2 := by decide
end ReversalSubstitutionAgreementGainsTest
