/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaDangerFinal

namespace MetaMathlibExt

-- Both forms of the carry boundary, and the zero last digit at the far endpoint.
example : 5 ∈ commaDangerFinalSet 3 1 := by rw [commaDangerFinalSet_three.1]; decide
example : 5 ∉ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide
example : 7 ∈ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide
example : 9 ∉ commaDangerFinalSet 3 2 := by rw [commaDangerFinalSet_three.2]; decide

-- The cutoff itself is a valid successor in the d = 1 interval.
example : IsCommaSucc 3 20 27 := by
  simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
  decide +kernel

example : IsCommaTerminal 3 22 ∨ ∀ m, IsCommaSucc 3 22 m → 27 ≤ m :=
  (commaDanger_final_iff_mem 3 1 3 5 (by decide) (by decide) (by decide) (by decide)).mpr
    (by rw [commaDangerFinalSet_three.1]; decide) |>.2.2

open Relation

-- The comma chain through 26 and 50, restricted to [20, 54).
private def chain : Finset ℕ := {24, 26, 33, 34, 38, 45, 46, 50}

private theorem chain_closed : ∀ n m : Fin 54, 20 ≤ n.val → IsCommaSucc 3 n.val m.val →
    (n.val ∈ chain ↔ m.val ∈ chain) := by
  simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
  decide +kernel

private theorem mem_chain_iff_of_path {x y : ℕ} (hx : 20 ≤ x) (hy : y < 54)
    (h : ReflTransGen (IsCommaSucc 3) x y) : x ∈ chain ↔ y ∈ chain := by
  induction h with
  | refl => rfl
  | @tail z y hpath hstep ih =>
    have hzlo := hx.trans (le_of_comma_path hpath)
    have hzhi := (le_of_comma_path (.single hstep)).trans_lt hy
    exact (ih hzhi).trans (chain_closed ⟨z, hzhi⟩ ⟨y, hy⟩ hzlo hstep)

private theorem interval_step_one_four : commaIntervalStep 3 1 1 3 4 := by
  apply comma_interval_step_iff.mpr
  change 0 < 4 ∧ 4 ≤ 9 ∧ ReflTransGen (IsCommaSucc 3) 26 50 ∧
    ∀ m, IsCommaSucc 3 50 m → 54 ≤ m
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have h₁ : IsCommaSucc 3 26 33 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    have h₂ : IsCommaSucc 3 33 34 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    have h₃ : IsCommaSucc 3 34 38 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    have h₄ : IsCommaSucc 3 38 45 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    have h₅ : IsCommaSucc 3 45 46 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    have h₆ : IsCommaSucc 3 46 50 := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    exact (((((ReflTransGen.single h₁).tail h₂).tail h₃).tail h₄).tail h₅).tail h₆
  · have hno : ∀ m : Fin 54, ¬ IsCommaSucc 3 50 m.val := by
      simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
      decide +kernel
    exact fun m hm => Nat.le_of_not_gt fun hlt => hno ⟨m, hlt⟩ hm

-- The only final offset in the next interval reached from 26 is 4, at 50.
example (v : ℕ) : commaIntervalStep 3 1 1 3 v ↔ v = 4 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ interval_step_one_four⟩
  obtain ⟨hv, hvle, hpath, hfinal⟩ := comma_interval_step_iff.mp h
  change ReflTransGen (IsCommaSucc 3) 26 (54 - v) at hpath
  change ∀ m, IsCommaSucc 3 (54 - v) m → 54 ≤ m at hfinal
  have hy : 54 - v < 54 := by omega
  have hmem := (mem_chain_iff_of_path (by decide) hy hpath).mp (by decide)
  have hnonfinal : ∀ n : Fin 54, n.val ∈ chain → n.val ≠ 50 →
      ∃ m : Fin 54, IsCommaSucc 3 n.val m.val := by
    simp only [isCommaSucc_iff, isCommaCandidate_iff, commaMsd_eq_div_log]
    decide +kernel
  by_contra! hv'
  obtain ⟨m, hm⟩ := hnonfinal ⟨54 - v, hy⟩ hmem (by change 54 - v ≠ 50; omega)
  exact (hfinal m.val hm).not_gt m.isLt

-- Among the final offsets before 27, only 1 can reach 50. The other point of this chain
-- before 27 in the same range is 24, whose offset 3 is not final.
example (u : ℕ) (hu : u ∈ commaDangerFinalSet 3 1) : commaIntervalStep 3 1 u 3 4 ↔ u = 1 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ interval_step_one_four⟩
  rw [commaDangerFinalSet_three.1] at hu
  have hpath : ReflTransGen (IsCommaSucc 3) (27 - u) 50 := (comma_interval_step_iff.mp h).2.2.1
  have hsource : ∀ u : Fin 8, u.val ∈ ({1, 2, 4, 5, 7} : Finset ℕ) → u.val ≤ 7 ∧
      (27 - u.val ∈ chain → u.val = 1) := by decide
  have hule : u ≤ 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    omega
  exact (hsource ⟨u, by omega⟩ hu).2
    ((mem_chain_iff_of_path (by omega) (by decide) hpath).mpr (by decide))

-- Reduced-graph clients: compare edges at a common source and at a phase-zero target.
example (v w : ℕ × ℕ × ℕ)
    (h₁ : commaReducedGraphEdge 3 (1, 1, 3) v) (h₂ : commaReducedGraphEdge 3 (1, 1, 3) w) :
    v = w :=
  (commaReducedGraphEdge_degree_le_one 3 (by decide)).1 (1, 1, 3) v w h₁ h₂

example (v w : ℕ × ℕ × ℕ)
    (h₁ : commaReducedGraphEdge 3 v (1, 5, 0)) (h₂ : commaReducedGraphEdge 3 w (1, 5, 0)) :
    v = w :=
  (commaReducedGraphEdge_degree_le_one 3 (by decide)).2 v w (1, 5, 0) h₁ h₂

end MetaMathlibExt
