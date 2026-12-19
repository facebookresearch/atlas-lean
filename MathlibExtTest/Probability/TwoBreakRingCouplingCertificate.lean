/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoBreakRingCouplingCertificate
import Mathlib.Tactic

/-! # Two extremal breaks for robust local coupling on a ring

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan distinguishes probability laws by events. The local coupling constraints and robust break certificate are established here. -/

namespace TwoBreakRingCouplingCertificateTest
open MathlibExt.Probability.TwoBreakRingCouplingCertificate

example : fits 3 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 2)
    (fun _ ↦ 1) (fun _ ↦ 1) 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
  norm_num [fits]

end TwoBreakRingCouplingCertificateTest
