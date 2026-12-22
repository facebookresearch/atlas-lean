/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleGapGeometricReversal
import Mathlib.Tactic

open InformationTheory Set

-- In a decaying signal a double interval first cannot be mistaken for one last.
example (r s : ℝ) (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    let F := fun x : ℝ => x*(1+x)
    (1/F (1/r),r)≠(s,F s) := by
  intro F e
  obtain ⟨u,ui,_,all⟩ := single_gap_geometric_reversal 2 (by norm_num)
  have hit := (all r hr.1 s hs.1).1.mp (by simpa [F,Finset.sum_range_succ] using e)
  have big : 1<1/u := (one_lt_div ui.1).mpr ui.2; linarith only [hit.1,big,hr.2]
