/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TwoSpeedLoadBalancing
import Mathlib.Tactic

namespace MathlibExtTest.GameTheory.TwoSpeedLoadBalancing

open MathlibExt.GameTheory.LoadBalancing MathlibExt.GameTheory.LoadBalancing.Related Finset
open scoped goldenRatio

-- With speeds 1 and 2, jobs 3, 2 and 1 have an equilibrium of makespan three. Reassigning
-- the two largest jobs simultaneously gives both machines delay two. Term-by-term payoffs
-- below use actual unilateral updates, not an assumed best-response table.
private def speeds : Fin 2 → ℝ := ![1,2]
private def jobs : Fin 3 → ℝ := ![3,2,1]
private def eqsched : Fin 3 → Fin 2 := ![0,1,1]
private def optsched : Fin 3 → Fin 2 := ![1,0,1]

private theorem sumJobs (D : Fin 3 → Fin 2) (j) : load jobs D j =
    (if D 0 = j then 3 else 0) + (if D 1 = j then 2 else 0) + (if D 2 = j then 1 else 0) := by
  simp [load,sum_filter,Fin.sum_univ_three,jobs,add_assoc]

example : Nash speeds jobs eqsched := by
  intro i j; fin_cases i <;> fin_cases j <;>
    norm_num [delay,sumJobs,speeds,eqsched,Function.update]

private theorem delays (D : Fin 3 → Fin 2) :
    time speeds jobs D = max (delay speeds jobs D 0) (delay speeds jobs D 1) := by
  apply le_antisymm
  · apply sup'_le; intro j _; fin_cases j
    · exact le_max_left ..
    · exact le_max_right ..
  · exact max_le (le_sup' _ (mem_univ _)) (le_sup' _ (mem_univ _))

example : time speeds jobs eqsched = 3 ∧ time speeds jobs optsched = 2 ∧
    ∀ D, 2 ≤ time speeds jobs D := by
  constructor
  · rw [delays]; norm_num [delay,sumJobs,speeds,eqsched]
  constructor
  · rw [delays]; norm_num [delay,sumJobs,speeds,optsched]
  · intro D
    have hs (j : Fin 2) : 0 < speeds j := by fin_cases j <;> norm_num [speeds]
    have vol := (nash_test_and_volume speeds hs jobs D).2
    have total : ∑ i, jobs i = 6 := by norm_num [Fin.sum_univ_three,jobs]
    have cap : ∑ j, speeds j = 3 := by norm_num [Fin.sum_univ_two,speeds]
    rw [total,cap] at vol; linarith

-- Zero optimum is handled without assigning a value to a 0/0 price ratio.
example (s : Fin 2 → ℝ) (A : Fin 0 → Fin 2) :
    time s (fun _ : Fin 0 => 0) A = 0 := by
  apply le_antisymm
  · apply sup'_le; intro j _; simp [delay,load]
  · have h : delay s (fun _ : Fin 0 => 0) A 0 ≤ time s (fun _ : Fin 0 => 0) A :=
      le_sup' _ (mem_univ _)
    simpa only [delay,load,univ_eq_empty,filter_empty,sum_empty,zero_div] using h

end MathlibExtTest.GameTheory.TwoSpeedLoadBalancing
