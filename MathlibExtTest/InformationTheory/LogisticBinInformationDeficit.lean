/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LogisticBinInformationDeficit
import Mathlib.Tactic

open Finset Real InformationTheory

-- A single quartile split retains 3/16 information rather than the 1/4
-- obtained by the optimal median split.
example : let b := fun i : ℕ => if i=0 then (0:ℝ) else if i=1 then 1/4 else 1
    let F := fun u t : ℝ => u/(u+(1-u)*exp t)
    let d := fun i => deriv (fun t => F (b (i+1)) t-F (b i) t) 0
    (∑ i∈range 2,d i^2/(b (i+1)-b i))=3/16 := by
  intro b F d
  have h := logistic_bin_information_deficit 2 (by decide) b (by rfl) (by norm_num [b])
    (by intro i hi; interval_cases i <;> norm_num [b])
  have e := h.2.2.1; rw [h.2.1] at e
  norm_num [Finset.sum_range_succ,b] at e
  dsimp only [d,F]; norm_num [Finset.sum_range_succ,b]
