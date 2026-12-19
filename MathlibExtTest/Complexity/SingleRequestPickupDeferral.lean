/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingleRequestPickupDeferral
import Mathlib.Tactic

open Finset

-- Enumerate singleton masks at both ends of the maximum deferral. Extend all
-- outcomes to six slots so that products are integer counts on a common space.
private def tickets (m hit miss : ℕ) :=
  (∑ x∈range (2^m),if (∑ j∈range m,if x.testBit j then 1 else 0)=1 then
    ∏ j∈range m,(if x.testBit j then hit else miss) else 0)*(hit+miss)^(6-m)

example : 4*tickets 3 1 1<3*tickets 2 1 1+tickets 6 1 1 ∧
    3*tickets 2 1 2+tickets 6 1 2<4*tickets 3 1 2 := by decide
