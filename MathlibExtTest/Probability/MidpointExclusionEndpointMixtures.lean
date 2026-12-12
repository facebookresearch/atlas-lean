/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MidpointExclusionEndpointMixtures
import Mathlib.Tactic

/-! # Recovering hidden midpoints from exclusion experiments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk matrices, pp. 35–37. Vadhan propagates row laws by a transition matrix. The exclusion experiment and inverse using one starting population are proved here. -/

namespace MidpointExclusionEndpointMixturesTest
open MathlibExt.Probability.MidpointExclusionEndpointMixtures
example : fits (fun _ : Bool ↦ 1/2) (fun _ ↦ 1/2) (fun _ _ ↦ 1/2) (fun _ _ ↦ 1/2) := by
  norm_num [fits,Fintype.sum_bool]
end MidpointExclusionEndpointMixturesTest
