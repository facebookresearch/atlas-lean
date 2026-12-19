/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricOrderRepairCutoff
import Mathlib.Tactic

open MathlibExt.Probability Finset

-- Directly convolve two finite laws with the geometric PMF at the crossing.
-- Their unsmoothed prefix differences in eighths are 2,−1,5,0. The only
-- problematic threshold becomes ordered precisely at survival factor 1/2.
example (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
    let p := (![2,0,6,0] : Fin 4 → ℝ); let q := (![0,3,0,5] : Fin 4 → ℝ)
    let cdf := fun (w : Fin 4 → ℝ) (k : ℕ) => ∑ i,if i.val≤k then w i*(1-t^(k+1-i.val))/8 else 0
    cdf p 0>cdf q 0 ∧ (cdf q 1≤cdf p 1 ↔ 1/2≤t) := by
  intro p q cdf; norm_num [p,q,cdf,Fin.sum_univ_succ]; constructor
  · linarith only [ht.2]
  · have h : 0<1-t := sub_pos.mpr ht.2
    constructor
    · intro e; by_contra! no; nlinarith only [mul_pos h (sub_pos.mpr no),e]
    · intro e; nlinarith only [mul_nonneg h.le (sub_nonneg.mpr e)]
