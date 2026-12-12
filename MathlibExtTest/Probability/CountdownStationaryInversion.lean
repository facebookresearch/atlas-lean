/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CountdownStationaryInversion
import Mathlib.Tactic

/-! # Stationary residual times of a countdown walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–36. Vadhan describes finite random-walk transition rows. The stationary countdown and inverse reset identities are proved here. -/

open MathlibExt.Probability.CountdownStationaryInversion
namespace CountdownStationaryInversionTest
-- A reset equally likely to start at either state has stationary masses 1/3 and 2/3.
private noncomputable def r (j : ℕ) : ℝ := if j=0 then 1/3 else 2/3
example : incoming 1 (fun _ ↦ 1/2) r 0=1/3 ∧ incoming 1 (fun _ ↦ 1/2) r 1=2/3 := by
  norm_num [incoming,r]
end CountdownStationaryInversionTest
