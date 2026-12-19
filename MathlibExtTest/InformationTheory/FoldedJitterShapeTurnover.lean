/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedJitterShapeTurnover
import Mathlib.Tactic

open Real Set InformationTheory

-- In the upper half of the admissible shift range, equal normalized readings
-- force equal displacements.
example (s t : ℝ) (hs : s∈Icc (1/2:ℝ) 1) (ht : t∈Icc (1/2:ℝ) 1) :
    let F := fun z : ℝ => (1/3+z^2-z^3/3)^2/(z^2+1/6)
    F s=F t → s=t := by
  intro F eq
  have h := folded_jitter_shape_turnover.2.2.2.1
  have root := sq_sqrt (by norm_num : (0:ℝ)≤5); have pos := sqrt_nonneg (5:ℝ)
  have le : (3-sqrt (5:ℝ))/4≤1/2 := by nlinarith only [root,pos]
  exact h.injOn ⟨le.trans hs.1,hs.2⟩ ⟨le.trans ht.1,ht.2⟩ eq
