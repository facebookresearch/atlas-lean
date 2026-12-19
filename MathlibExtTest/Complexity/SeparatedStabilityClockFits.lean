/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SeparatedStabilityClockFits
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Degrees 2 and 3 hit the same first reading at 1/8 and 1/4, while at 1/5
-- all four positive-degree powers miss it. The obstruction persists for small excess.
open Set in
example :
    let good := fun (t e : ℝ) => ∃ w : Fin 4 → ℝ,(∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      (∑ i,w i*(t^(i.val+1))^1)=1/64 ∧ (∑ i,w i*(t^(i.val+1))^2)=(1/64)^2+e
    ∃ E>0,∀ e∈Ioo (0:ℝ) E,((1:ℝ)/8<1/5 ∧ good (1/8) e) ∧
      ¬good (1/5) e ∧ ((1:ℝ)/5<1/4 ∧ good (1/4) e) := by
  intro good; apply separated_stability_clock_fits (N := 4) _ _ _ _ (by norm_num) 1 2
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
