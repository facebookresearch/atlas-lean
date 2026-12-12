/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EndpointClockTiltResponse
import Mathlib.Tactic

/-! # Discount response of an endpoint clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite random-walk transition probabilities, pp. 35–36. Vadhan describes finite walks through their transitions. The endpoint-conditioned clock response is proved here. -/

open MathlibExt.Probability.EndpointClockTiltResponse
namespace EndpointClockTiltResponseTest
-- Two equally weighted endpoint histories of lengths 0 and 1 give mean 2/3 at factor 2.
example : duration (fun _ : Bool ↦ 1) Bool.toNat 2=2/3 := by norm_num [duration,Fintype.sum_bool]
end EndpointClockTiltResponseTest
