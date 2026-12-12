/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StreakAcquisitionTransform
import Mathlib.Tactic

open Finset InformationTheory

-- Three successive fair successes take fourteen draws on average and their
-- waiting-time generating function at 1/2 is exactly 1/43.
example : let F := fun z : ℝ => ∑ i ∈ range 3,(1/2:ℝ)^i*(1-1/2)*z^(i+1)
    let G := fun z : ℝ => ∑' h : ℕ,(F z)^h*((1/2)*z)^3
    G (1/2)=1/43 ∧ ∀ E : ℕ → ℝ,E 3=0 →
      (∀ i<3,E i=1+(1/2)*E (i+1)+(1-1/2)*E 0) → E 0=14 := by
  intro F G
  have h := streak_acquisition_transform (1/2) ⟨by norm_num,by norm_num⟩ 3
  have a := h.1 (1/2) ⟨by norm_num,by norm_num⟩
  change G (1/2)=_ at a; refine ⟨by rw [a]; norm_num [sum_range_succ],?_⟩
  intro E fin eq; have v := h.2.2.2.1 E fin eq; rw [v]; norm_num [sum_range_succ]
