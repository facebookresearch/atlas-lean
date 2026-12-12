/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryBridgeMiddleRisk
import Mathlib.Tactic

open InformationTheory Finset

-- With side attenuations 1/2 and 1/4 the least squared risk is 5/7,
-- even allowing nonlinear reports on the two endpoint bits.
example : let s := fun i : Bool => if i then (1:ℝ) else -1
    let p := fun i a b : Bool => (1+(1/2)*s i*s a)*(1+(1/4)*s i*s b)/8
    let K := fun h : Bool → Bool → ℝ => ∑ a,∑ b,∑ i,p i a b*(s i-h a b)^2
    ∃ h,K h=5/7 ∧ ∀ f,K h≤K f := by
  intro s p K
  have z := binary_bridge_middle_risk (1/2) (1/4) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  exact ⟨_,z.1.trans (by norm_num),fun f => (z.2 f).2.1⟩
