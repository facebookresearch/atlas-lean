/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.FrontierPenaltyThresholdPlateauInverse
public meta import CSLibExt.Computability.Languages.FrontierPenaltyThresholdPlateauInverse

import Mathlib.Tactic
open PrunePrice Finset
-- At price one the two gains 0 and 2 can be pooled: expanding just their prerequisite is worse.
private def E (i j : Fin 2) := i=0 ∧ j=1
private def g (i : Fin 2) : ℚ := if i=0 then 0 else 2
example : (∑ i ∈ ({0,1} : Finset (Fin 2)),(g i-1))=0 ∧
    ∀ U : Finset (Fin 2),closed E U → (∑ i ∈ U,(g i-1))≤0 := by
  constructor; · norm_num [g]
  intro U h
  have low (h1 : (1:Fin 2) ∈ U) : (0:Fin 2) ∈ U := h _ h1 _ ⟨rfl,rfl⟩
  have rwU : univ.filter (fun i : Fin 2 => i ∈ U)=U := by simp
  rw [←rwU,Finset.sum_filter,Fin.sum_univ_two]
  by_cases a : (0:Fin 2) ∈ U <;> by_cases b : (1:Fin 2) ∈ U <;> norm_num [g,a,b] at *
