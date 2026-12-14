/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoStratumBorrowingSafetyBand
import Mathlib.Tactic

open InformationTheory

-- At n=8 the permissible target coefficients end at 3/8 and 5/8. A target at 1/4
-- therefore forces *some* admissible pair above the homogeneous risk, for every blend.
example (w : ℝ) :
    ∃ p∈Set.Icc (0:ℝ) 1,∃ q∈Set.Icc (0:ℝ) 1, |p-q|≤1/4 ∧
      1/64 < w^2/8*p*(1-p)+(1-w)^2/8*q*(1-q)+(w-1/4)^2*(p-q)^2 := by
  have h := (two_stratum_borrowing_safety_band 8 (by decide) (1/4) w (1/4) (by norm_num)).2
  by_contra! bad
  have impossible := h.mp (by
    rintro r ⟨p,hp,q,hq,dist,rfl⟩; convert bad p hp q hq dist using 1; norm_num)
  norm_num at impossible
