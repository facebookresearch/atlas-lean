/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindSingleReportOracleRegret
import Mathlib.Tactic

open InformationTheory Set

-- No report rule is uniformly within one twenty-eighth of the known-channel risk.
example : let V := fun k : ℝ => if 2*k^2≤1 then (1-k^2)/4 else 1/(16*k^2)
    ¬∃ x y : ℝ,∀ k∈Icc (0:ℝ) 1,∀ p∈Icc (0:ℝ) 1,
      let q := 1/2+k*(p-1/2); (1-q)*(x-p)^2+q*(y-p)^2≤V k+1/28 := by
  intro V; rintro ⟨x,y,h⟩
  have le : (1/27:ℝ)≤1/28 := by apply blind_single_report_oracle_regret.1.2; exact ⟨x,y,h⟩
  norm_num at le
