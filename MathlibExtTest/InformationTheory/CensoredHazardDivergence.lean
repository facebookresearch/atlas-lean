/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CensoredHazardDivergence
import Mathlib.Tactic

open Real InformationTheory

-- An identical first inspection does not make a differing second one redundant:
-- exactly half the second inspection's KL divergence is retained.
example : let u : List (ℝ × ℝ) := [(1/2,1/2)]
    let v : List (ℝ × ℝ) := [(1/4,1/2)]
    let K := fun l : List (ℝ × ℝ) => l.foldr
      (fun z (F : ℝ → ℝ → ℝ) p q => p*z.1*log ((p*z.1)/(q*z.2))+F (p*(1-z.1)) (q*(1-z.2)))
      (fun p q => p*log (p/q)) 1 1
    K u < K (u++v) := by
  intro u v K
  have h := censored_hazard_divergence u v (by
    intro z hz; simp [u,v] at hz; rcases hz with rfl|rfl <;> norm_num [Set.mem_Ioo])
  refine lt_of_le_of_ne h.2.1 ?_; intro e
  have bad := h.2.2.mp e (1/4,1/2) (by simp [v]); norm_num at bad
