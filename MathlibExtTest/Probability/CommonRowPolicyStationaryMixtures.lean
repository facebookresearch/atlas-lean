/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonRowPolicyStationaryMixtures
import Mathlib.Tactic

/-! # Stationary laws of mixtures at one control state

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite random-walk transitions, pp. 35–37. Vadhan describes matrix evolution of finite walks. The change of mixture weights between the control row and its stationary law is proved here. -/

open MathlibExt.Probability.CommonRowPolicyStationaryMixtures
namespace CommonRowPolicyStationaryMixturesTest
-- At the control state equally weighted rows 0 and 1 give one half.
example : policy true (fun _ : Bool ↦ 1/2) (fun b _ _ ↦ if b then 1 else 0)
    (fun _ _ ↦ 0) true false=1/2 := by norm_num [policy,Fintype.sum_bool]
end CommonRowPolicyStationaryMixturesTest
