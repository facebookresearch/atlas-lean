/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HoneycombBridge
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

namespace HoneycombBridgeTest

private def downOrigin : HoneycombVertex := ⟨0, 0, true⟩

private def unitBridge : BridgePath 1 where
  vertices := [origin, downOrigin]
  distinct := by decide
  connected := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨0, rfl⟩
  source := rfl
  terminal := ⟨0, rfl⟩
  inStrip := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> norm_num [origin, downOrigin]

-- The unit bridge has two listed vertices but only one edge.
example : weight unitBridge = criticalActivity ^ 2 := rfl

example : lengthWeight unitBridge = 2 * criticalActivity ^ 2 := rfl

-- At height one the corridor has radius zero, but the down endpoint has coordinate 1/2.
example : ¬ InLogCorridor unitBridge := by
  intro h
  have hbound := h downOrigin (by simp [unitBridge])
  norm_num [horizontal, downOrigin] at hbound

-- The down-to-up direction is the reverse of the same lattice step, not the same translation.
example : Adjacent (⟨-1, 0, true⟩ : HoneycombVertex) origin := by
  exact Adjacent.symm ⟨1, rfl⟩

end HoneycombBridgeTest
