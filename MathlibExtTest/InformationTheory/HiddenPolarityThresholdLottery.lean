/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenPolarityThresholdLottery
import Mathlib.Tactic

open InformationTheory Set

-- At bias one quarter, a one-success bit beats majority locally, but is absent in every optimum.
example (a b : ℝ) (ap : 0≤a) (bp : 0≤b) (sum : a+b≤1) :
    let A:ℝ:=432/37; let M:ℝ:=48/5; let Z:ℝ:=16/7
    M<A ∧ (min (a*A+b*Z+(1-a-b)*M) (b*A+a*Z+(1-a-b)*M)=M ↔ a=0 ∧ b=0) := by
  intro A M Z; refine ⟨by norm_num [A,M],?_⟩
  have h:=(hidden_polarity_threshold_lottery (1/4) (by constructor <;> norm_num)).2 a b ap bp sum
  norm_num at h; dsimp only [A,M,Z]; constructor
  · intro e; have z:=h.mp (by simpa using e); exact ⟨z.2,z.1 ▸ z.2⟩
  · rintro ⟨rfl,rfl⟩; norm_num
