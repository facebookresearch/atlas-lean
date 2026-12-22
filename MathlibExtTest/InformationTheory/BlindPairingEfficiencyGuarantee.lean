/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindPairingEfficiencyGuarantee
import Mathlib.Tactic

open InformationTheory Set

-- Five sixths is impossible regardless of how many paired observations one plans to use.
example : let V := fun k u : ℝ => (1+u)*(u+k^2)/(u^2+2*u+k^2)
    ¬∃ u>0,∀ k∈Ioo (0:ℝ) 1,∀ v>0,(5/6)*(1-V k v)≤1-V k u := by
  intro V; rintro ⟨u,up,h⟩
  have le : (5/6:ℝ)≤2*(Real.sqrt 2-1) := by
    apply blind_pairing_efficiency_guarantee.1.2; exact ⟨u,up,h⟩
  have sq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have low : 17/12≤Real.sqrt 2 := by linarith only [le]
  nlinarith only [sq,mul_nonneg (sub_nonneg.mpr low)
    (show 0≤Real.sqrt 2+17/12 by positivity)]
