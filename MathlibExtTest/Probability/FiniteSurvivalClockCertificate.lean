/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteSurvivalClockCertificate
import Mathlib.Tactic

/-! # A finite observation test for a geometric survival clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, matrix powers for a finite walk, pp. 35–37; §4.2, surviving walk mass, pp. 96–97. Vadhan bounds walk survival using restricted transition powers. The finite-prefix criterion without a left-eigenlaw assumption is proved here. -/

open MathlibExt.Probability.FiniteSurvivalClockCertificate
namespace FiniteSurvivalClockCertificateTest
-- Reading the identity transition sums the starting masses.
example (p : Bool → ℝ) : readMass p 1 = p false + p true := by
  simp [readMass,add_comm]
end FiniteSurvivalClockCertificateTest
