/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnequalLagPrevalenceWindow
import Mathlib.Tactic

open InformationTheory Set

-- With readings 2/3 and 1/3, some prevalence below one half fits at lag three
-- but does not fit at lag two.
example : let fit := fun (n : ℕ) (m : ℝ) => m∈Ioo (0:ℝ) 1 ∧
      ∃ v∈Ioo (0:ℝ) 1,∃ r∈Ioo (0:ℝ) 1,2/3=m+(1-m)*v*r ∧ 1/3=m-m*v*r^(n+2)
    ∃ m∈Ioo (1/3:ℝ) (1/2),fit 1 m ∧ ¬fit 0 m := by
  intro fit
  obtain ⟨L,li,window,late⟩ := unequal_lag_prevalence_window (2/3) (1/3) (by norm_num) 0
  refine ⟨L,?_,late,fun f => (lt_irrefl L) ((window L).mp f).1⟩
  norm_num at li; exact li
