/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeReportAgreementInterval
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let obs := fun (M : Fin 3 → Fin 3 → Fin 3 → ℝ) =>
      (∀ i j k,0≤M i j k) ∧ (∀ i,(∑ j,∑ k,M i j k)=1/3) ∧
      (∀ j,(∑ i,∑ k,M i j k)=1/3) ∧ (∀ k,(∑ i,∑ j,M i j k)=1/3) ∧
      (∑ i,∑ j,∑ k,if i=j then M i j k else 0)=1/2 ∧
      (∑ i,∑ j,∑ k,if j=k then M i j k else 0)=1/2 ∧
      (∑ i,∑ j,∑ k,if i=k then M i j k else 0)=1/2
    let fits := fun (t : ℝ) => ∃ M,obs M ∧ (∑ i,M i i i)=t
    fits (1/4) ∧ fits (1/2) ∧ ¬fits 0 := by
  intro obs fits; have h t : fits t ↔ t∈Set.Icc (1/4:ℝ) (1/2) := by
    have e := three_report_agreement_interval (1/2) (1/2) (1/2) t
    simpa only [fits,obs,and_assoc,show max (0:ℝ) ((1/2+1/2+1/2-1)/2)=1/4 by norm_num,
      min_self] using e
  rw [h,h,h]; norm_num [Set.mem_Icc]
