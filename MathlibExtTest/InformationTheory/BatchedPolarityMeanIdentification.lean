/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BatchedPolarityMeanIdentification
import Mathlib.Tactic

open InformationTheory

-- Two different balanced devices agree at both batch sizes, but not on adjacent flips.
example :
    let avg := fun (a : ℝ) (n : ℕ) =>
      let p := (1-a^n)/(1-(a*a)^n)
      ((∑ j ∈ Finset.range n, a^(j+1)*p) +
        ∑ j ∈ Finset.range n, (1-a^(j+1)*(1-a^n*p))) / (2*n)
    avg (1/4) 1=avg (3/4) 1 ∧ avg (1/4) 2=avg (3/4) 2 ∧
      (1-1/4:ℝ)^2/(1-1/4*1/4) ≠ (1-3/4:ℝ)^2/(1-3/4*3/4) := by
  have h := @batched_polarity_mean_identification (1/4) (1/4) (3/4) (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m := h.1.mpr (Or.inr ⟨rfl,rfl⟩)
  exact ⟨m.1,m.2,by norm_num⟩
