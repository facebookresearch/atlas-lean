/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindContentionAttemptLottery
import Mathlib.Tactic

open InformationTheory Set

-- For one or three senders, the optimal dilution is used in 32 of 43 slots on average.
example : let G:=fun p : ℝ=>p*(1-p)^2/((1/3)*(1-1/3)^2)
    ∃ s∈Ioo (0:ℝ) 1,s=32/43 ∧ s*(1/2)+(1-s)=27/43 ∧ s*G (1/2)+(1-s)*G 1=27/43 := by
  intro G; obtain ⟨s,hs,l,r⟩:=(blind_contention_attempt_lottery.{0} 0).2.2.1
  norm_num at l r; refine ⟨s,hs,by linarith,by linarith,?_⟩
  norm_num [G]; linarith
