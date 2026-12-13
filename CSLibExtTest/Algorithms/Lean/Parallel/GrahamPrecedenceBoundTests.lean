/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.GrahamPrecedenceBound
import Mathlib.Tactic

/-!
# Tests for Graham's bound with precedence constraints

Three unit jobs on two machines, job `0` before job `1` and job `2` free:

* the schedule that starts jobs `0` and `2` at slot `0` and job `1` at slot `1` is greedy and
  finishes at `2`, so by the bound every schedule of these jobs takes at least `2` slots;
* the schedule that delays job `2` to slot `5` finishes at `6`, beyond the bound, so it is not
  greedy;
* greedy schedules of these jobs exist.
-/

namespace Cslib.Algorithms.Lean.Parallel

open Finset

-- Job `0` precedes job `1`; job `2` is free.
private def G₃ : Digraph (Fin 3) := ⟨fun i j => i = 0 ∧ j = 1⟩

private theorem acyclic_G₃ : G₃.IsAcyclic :=
  Digraph.isAcyclic_iff_wellFounded.mpr
    (Subrelation.wf (r := (measure fun k : Fin 3 => k.val).rel)
      (fun {i j} (h : G₃.Adj i j) => by
        obtain ⟨rfl, rfl⟩ := h
        exact (Nat.zero_lt_one : (0 : ℕ) < 1))
      (measure fun k : Fin 3 => k.val).wf)

-- Jobs `0` and `2` start at slot `0`, job `1` at slot `1`.
private def S₃ : PrecedenceSchedule G₃ (fun _ => 1) 2 where
  start := ![0, 1, 0]
  duration_pos _ := Nat.one_pos
  machines_pos := two_pos
  acyclic := acyclic_G₃
  precedence := by
    intro i j h
    obtain ⟨rfl, rfl⟩ := h
    decide
  capacity := by
    intro t
    rw [slotLoad_unit]
    rcases t with _ | _ | t
    · decide
    · decide
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k _ => by fin_cases k <;> simp)]
      omega

private theorem greedy_S₃ : S₃.Greedy := by
  intro t j htj hpre
  fin_cases j
  · simp [S₃] at htj
  · have ht : t = 0 := by
      simp [S₃] at htj
      omega
    subst ht
    have := hpre 0 ⟨rfl, rfl⟩
    simp [S₃] at this
  · simp [S₃] at htj

private theorem makespan_S₃ : (univ.sup fun j => S₃.start j + 1) = 2 := by
  decide

-- Every schedule of these jobs takes at least two slots.
example (S' : PrecedenceSchedule G₃ (fun _ => 1) 2) : 2 ≤ univ.sup fun j => S'.start j + 1 := by
  have h := ((PrecedenceSchedule.greedy_makespan_bound G₃ (fun _ => 1) 2).1 S₃ greedy_S₃).2 S'
  rw [makespan_S₃] at h
  omega

-- Job `2` delayed to slot `5`.
private def S₃' : PrecedenceSchedule G₃ (fun _ => 1) 2 where
  start := ![0, 1, 5]
  duration_pos _ := Nat.one_pos
  machines_pos := two_pos
  acyclic := acyclic_G₃
  precedence := by
    intro i j h
    obtain ⟨rfl, rfl⟩ := h
    decide
  capacity := by
    intro t
    rw [slotLoad_unit]
    refine (card_le_one.mpr fun a ha b hb => ?_).trans (by norm_num)
    rw [mem_filter] at ha hb
    have h : (![0, 1, 5] : Fin 3 → ℕ) a = ![0, 1, 5] b := ha.2.trans hb.2.symm
    fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem makespan_S₃' : (univ.sup fun j => S₃'.start j + 1) = 6 := by
  decide

-- It finishes at `6`, beyond Graham's bound, so it is not greedy.
example : ¬ S₃'.Greedy := by
  intro h
  have hbound := ((PrecedenceSchedule.greedy_makespan_bound G₃ (fun _ => 1) 2).1 S₃' h).1
  have hspan : PrecedenceSchedule.span G₃ (fun _ => 1) ≤ 3 :=
    (PrecedenceSchedule.span_le_iff _ _ 3).mpr fun c _ => by simpa using card_le_univ c
  rw [makespan_S₃'] at hbound
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hbound
  omega

-- Greedy schedules of these jobs exist.
example : ∃ S : PrecedenceSchedule G₃ (fun _ => 1) 2, S.Greedy :=
  (PrecedenceSchedule.greedy_makespan_bound G₃ (fun _ => 1) 2).2 (fun _ => Nat.one_pos) two_pos
    acyclic_G₃

end Cslib.Algorithms.Lean.Parallel
