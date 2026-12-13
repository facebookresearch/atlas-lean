/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoxMeanAttenuationFrontier
import Mathlib.Tactic

open InformationTheory Finset

-- With target weights 1 and 4 and precisions 2 and 1, the lighter coefficient
-- can remain one exactly up to noise multiplier seven.
example (c : ℝ) (cp : 0<c) : let t : Fin 2 → ℝ := ![1,4]; let p : Fin 2 → ℝ := ![2,1]
    let C := fun v : Fin 2 → ℝ => (∑ i,|t i-v i|)^2+c*∑ i,(v i)^2/p i
    (∃ v,v 0=1 ∧ ∀ w,C v≤C w) ↔ c≤7 := by
  intro t p C
  have h := (box_mean_attenuation_frontier t p (by intro i; fin_cases i <;> norm_num [t])
    (by intro i; fin_cases i <;> norm_num [p]) 0 c cp ⟨1,by norm_num [t,p]⟩).2
  change (∃ v,v 0=t 0 ∧ ∀ w,C v≤C w) ↔ _
  apply h.trans; norm_num [t,p,Fin.sum_univ_succ]; constructor <;> intro h <;> linarith
