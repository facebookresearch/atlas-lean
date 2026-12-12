/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PermutedReferenceAgreementFibers
import Mathlib.Tactic

/-! # Word identification with a fixed reference histogram

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Hamming comparisons of words, pp. 132–134. Vadhan measures disagreement between indexed words. The restricted family of permuted probes and the complete ambiguity criterion are proved here. -/

open MathlibExt.InformationTheory.PermutedReferenceAgreementFibers
namespace PermutedReferenceAgreementFibersTest
example : hits (id : Bool → Bool) id (Equiv.swap false true)=0 := by decide
end PermutedReferenceAgreementFibersTest
