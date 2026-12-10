/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.BridgeBounds

/-!
# Hammersley-Welsh bridge decomposition

Every self-avoiding walk splits into two half-plane walks, and every half-plane walk into
bridges of strictly monotone heights. With the critical bridge bound this makes the
generating function converge below the critical activity.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

theorem summable_sawCount_of_lt {x : ℝ} (hx0 : 0 < x) (hx : x < criticalActivity) :
    Summable fun n ↦ (sawCount n : ℝ) * x ^ n := by
  sorry

end Combinatorics.HoneycombSAW
