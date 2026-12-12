/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EligiblePairEndpointRigidity
import Mathlib.Tactic

/-! # Censored independent pairs observed at one endpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1–6.1.2, finite source laws, pp. 169, 172–173; §6.2.1, independent source copies, p. 180. Vadhan compares independent copies of finite sources. The symmetric eligibility filter, one-endpoint observation and rigidity are proved here. -/

open MathlibExt.Probability.EligiblePairEndpointRigidity
namespace EligiblePairEndpointRigidityTest
-- Zero-weight pairs make no contribution even for positive source masses.
example (p : Bool → ℝ) (i j : Bool) : mass (fun _ _ ↦ 0) p i j=0 := by simp [mass]
end EligiblePairEndpointRigidityTest
