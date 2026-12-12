/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IdenticalMachineTightSchedules
import Mathlib.Tactic

open Finset MathlibExt.GameTheory.LoadBalancing

-- The three-job assertion stops being true with just one additional job. Neither machine
-- is empty; each heavy job is indifferent between staying and moving to the other machine.
private def w : Fin 4 → ℝ := ![2,2,1,1]
private def bad : Fin 4 → Fin 2 := ![0,0,1,1]
private def good : Fin 4 → Fin 2 := ![0,1,0,1]

private theorem work (D : Fin 4 → Fin 2) (j : Fin 2) : load w D j =
    (if D 0 = j then 2 else 0) + (if D 1 = j then 2 else 0) +
    (if D 2 = j then 1 else 0) + (if D 3 = j then 1 else 0) := by
  simp [load,sum_filter,Fin.sum_univ_four,w,add_assoc]

private theorem two (D : Fin 4 → Fin 2) : makespan w D = max (load w D 0) (load w D 1) := by
  apply le_antisymm
  · apply sup'_le; intro j _; fin_cases j
    · exact le_max_left ..
    · exact le_max_right ..
  · exact max_le (load_le_makespan ..) (load_le_makespan ..)

example : IsPureNash w bad ∧ makespan w bad = 4 ∧ makespan w good = 3 ∧
    ∀ D : Fin 4 → Fin 2, 3 ≤ makespan w D := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j _; rw [work,work]; fin_cases i <;> fin_cases j <;> norm_num [bad,w]
  · rw [two]; norm_num [work,bad]
  · rw [two]; norm_num [work,good]
  · intro D; have h := sum_weight_le_mul_makespan w D
    rw [show ∑ i, w i = 6 by norm_num [Fin.sum_univ_four,w]] at h; norm_num at h; linarith

-- A critical machine occupied by a single job gives equality, even with idle machines.
example (w : Fin 1 → ℝ) (hw : ∀ i, 0 ≤ w i) (A B : Fin 1 → Fin 3) (eq : IsPureNash w A)
    (critical : load w A (A 0) = makespan w A) : makespan w A ≤ makespan w B := by
  apply (critical_count_bound w hw A B eq (A 0) critical 1 ?_ (by decide)).2 rfl
  have h : univ.filter (fun i => A i = A 0) = ({0} : Finset (Fin 1)) := by
    ext i; fin_cases i; simp
  rw [h,card_singleton]
