/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MissingResponseMinimaxWeights
import Mathlib.Tactic

open Finset InformationTheory

-- With observation probability 1/2, unit mean bound and conditional variance 1/2,
-- the optimal effective weight is 1/3 rather than the unbiased effective weight one.
example : let R := fun c : Unit → ℝ => (∑ i,(1-c i)*(1:ℝ))^2 +
      ∑ i,(c i)^2/(1/2)*(1/2+(1-1/2)*(1:ℝ)^2)
    ∀ c : Unit → ℝ, (∀ i,c i ∈ Set.Icc 0 1) → (R c=2/3 ↔ c=(fun _ => 1/3)) := by
  intro R
  have h := (missing_response_minimax_weights (fun _ : Unit => 1/2) (fun _ => 1) (fun _ => 1/2)
    (by intro; norm_num [Set.mem_Ioc]) (by intros; norm_num) (by intros; norm_num)).2
  obtain ⟨t,ht,bal,_,best⟩ := h; norm_num at ht bal
  rw [min_eq_right (by linarith only [ht.2] : t/2 ≤ 1)] at bal
  have eq : t=2/3 := by linarith only [bal]
  intro c hc; have tie := (best c hc).2
  rw [eq] at tie
  let q := fun _ : Unit => min (1:ℝ) ((2/3)*1/((1/2+(1-1/2)*1^2)/(1/2)))
  change R c=R q ↔ c=q at tie
  have qq : q=(fun _ => 1/3) := by funext i; norm_num [q]
  rw [qq] at tie
  have val : R (fun _ => 1/3)=2/3 := by norm_num [R]
  simpa only [val] using tie
