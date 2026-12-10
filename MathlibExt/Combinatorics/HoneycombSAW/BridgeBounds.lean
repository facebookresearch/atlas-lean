/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Observable

/-!
# Critical bridge bounds from the boundary identity

From the boundary identity: the critical bridge mass of every strip is at most one, and the
self-avoiding-walk generating function diverges at the critical activity (Duminil-Copin and
Smirnov, Section 3: either some side term stays positive as the parallelogram widens, or
`A_{T+1} - A_T ≤ x_c B_{T+1}^2` forces `B_T ≥ c / T`).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

theorem bridge_bound {h : ℕ} (hh : 1 ≤ h) : Summable (weight (h := h)) ∧ stripMass h ≤ 1 := by
  sorry

theorem not_summable_sawCount_critical :
    ¬ Summable fun n ↦ (sawCount n : ℝ) * criticalActivity ^ n := by
  sorry

end Combinatorics.HoneycombSAW
