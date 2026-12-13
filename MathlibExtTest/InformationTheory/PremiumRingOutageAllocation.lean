/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PremiumRingOutageAllocation
import Mathlib.Tactic

open InformationTheory Set

-- At double price a tenth share is optimal on five sites but impossible on four.
example : (∃ a b c d : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 1/10+a+b+c+d=1 ∧
      let cap:=(1:ℝ)-1/2*(1+1/10); 1/10+a≤cap ∧ a+b≤cap ∧ b+c≤cap ∧ c+d≤cap ∧ d+1/10≤cap) ∧
    ¬∃ a b c : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 1/10+a+b+c=1 ∧
      let cap:=(1:ℝ)-1/2*(1+1/10); 1/10+a≤cap ∧ a+b≤cap ∧ b+c≤cap ∧ c+1/10≤cap := by
  have h:=(premium_ring_outage_allocation 1 (by norm_num)).2.2 (1/10)
  norm_num at h ⊢; exact ⟨h.2,h.1⟩
