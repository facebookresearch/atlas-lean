/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DyadicDonorGapCertificate
import Mathlib.Tactic

/-! # Likelihood-equivalent dyadic donor histories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7, p. 163. Vadhan permits either secret to supply an answer. The persistent random donor and single-setting gap equivalence are derived here. -/

namespace DyadicDonorGapCertificateTest
open MathlibExt.InformationTheory.DyadicDonorGapCertificate

example : score ![1,1,0,0,0,1] 2 1 = score ![0,0,1,2,0,0] 2 1 := by decide

end DyadicDonorGapCertificateTest
