/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.NA.MultiDiscountedSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Discounted-sum automata tests -/

open Cslib Cslib.Automata
open scoped BigOperators

namespace MultiDiscountedSumTest

private def automaton : MultiDiscountedSum (Fin 3) Bool where
  toNA := {
    start := {0}
    Tr := fun s a t ↦
      (s = 0 ∧ a = false ∧ (t = 0 ∨ t = 1)) ∨ (s = 1 ∧ a = true ∧ t = 2) ∨
        (s = 2 ∧ a = true ∧ t = 2) }
  weight := fun e ↦ if e.val.1 = 0 then (if e.val.2.2 = 0 then 1 else 1 / 2)
    else if e.val.1 = 1 then 2 else 0
  discount := fun e ↦ if e.val.1 = 0 then (if e.val.2.2 = 0 then 3 else 2)
    else if e.val.1 = 1 then 5 else 2
  one_lt_discount := by intro e; split <;> split <;> norm_num

private theorem step00 : automaton.toNA.Tr 0 false 0 := by simp [automaton]
private theorem step01 : automaton.toNA.Tr 0 false 1 := by simp [automaton]
private theorem step12 : automaton.toNA.Tr 1 true 2 := by simp [automaton]
private theorem step22 : automaton.toNA.Tr 2 true 2 := by simp [automaton]

private def exampleRun : automaton.FiniteRun [false, false, true] where
  first := 0
  last := 2
  states := [0, 0, 1, 2]
  initial := rfl
  execution := .stepL step00 (.stepL step01 (.stepL step12 (.refl 2)))

-- The earlier factors are 3 and 2. Including the current factor gives a different value.
example : exampleRun.value = 3 / 2 := by
  let f (i : Fin 3) (j : Fin i.val) : ℝ :=
    (automaton.discount (exampleRun.edge (j.castLE i.isLt.le)) : ℝ)⁻¹
  let w (i : Fin 3) : ℝ := automaton.weight (exampleRun.edge i)
  change (∑ i : Fin 3, w i * ∏ j, f i j) = _
  rw [Fin.sum_univ_three]
  calc
    _ = w 0 * 1 + w 1 * f 1 (0 : Fin 1) + w 2 * (f 2 (0 : Fin 2) * f 2 (1 : Fin 2)) :=
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg (w 0 * ·) (Fin.prod_univ_zero (f 0)))
          (congrArg (w 1 * ·) (Fin.prod_univ_one (f 1))))
        (congrArg (w 2 * ·) (Fin.prod_univ_two (f 2)))
    _ = _ := by
      change ((1 : ℚ) : ℝ) * 1 + ((1 / 2 : ℚ) : ℝ) * ((3 : ℚ) : ℝ)⁻¹ +
        ((2 : ℚ) : ℝ) * (((3 : ℚ) : ℝ)⁻¹ * ((2 : ℚ) : ℝ)⁻¹) = _
      norm_num

private def cheaperRun : automaton.FiniteRun [false] where
  first := 0
  last := 1
  states := [0, 1]
  initial := rfl
  execution := .of_tr step01

private def dearerRun : automaton.FiniteRun [false] where
  first := 0
  last := 0
  states := [0, 0]
  initial := rfl
  execution := .of_tr step00

private theorem value_singleton {a : Bool} (r : automaton.FiniteRun [a]) :
    r.value = (automaton.weight (r.edge 0) : ℝ) := by
  let f (i : Fin 1) (j : Fin i.val) : ℝ :=
    (automaton.discount (r.edge (j.castLE i.isLt.le)) : ℝ)⁻¹
  change (∑ i : Fin 1, (automaton.weight (r.edge i) : ℝ) * ∏ j, f i j) = _
  rw [Fin.sum_univ_one]
  calc
    _ = (automaton.weight (r.edge 0) : ℝ) * 1 :=
      congrArg ((automaton.weight (r.edge 0) : ℝ) * ·) (Fin.prod_univ_zero (f 0))
    _ = _ := mul_one _

example : dearerRun.value = 1 := by
  rw [value_singleton]
  change ((1 : ℚ) : ℝ) = 1
  norm_num

example : automaton.finiteValue [false] = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun r ↦ ?_)
  · have h : cheaperRun.value = 1 / 2 := by
      rw [value_singleton]
      change ((1 / 2 : ℚ) : ℝ) = 1 / 2
      norm_num
    simpa only [h, MultiDiscountedSum.finiteValue] using
      iInf_le (fun r : automaton.FiniteRun [false] ↦ (r.value : EReal)) cheaperRun
  · rw [EReal.coe_le_coe_iff, value_singleton]
    have hfirst : r.first = 0 := r.initial
    have hs : (r.edge 0).val.1 = 0 := r.execution.start.trans hfirst
    change (1 / 2 : ℝ) ≤ ((if (r.edge 0).val.1 = 0 then
      (if (r.edge 0).val.2.2 = 0 then 1 else 1 / 2) else
      if (r.edge 0).val.1 = 1 then 2 else 0 : ℚ) : ℝ)
    by_cases ht : (r.edge 0).val.2.2 = 0 <;> norm_num [hs, ht]

example : automaton.finiteValue [] = 0 := automaton.finiteValue_nil ⟨0, rfl⟩

example : automaton.finiteValue [true] = ⊤ := by
  refine top_unique (le_iInf fun r ↦ ?_)
  have hfirst : r.first = 0 := r.initial
  have hs : (r.edge 0).val.1 = 0 := r.execution.start.trans hfirst
  have notStep (s t : Fin 3) (h : s = 0) : ¬ automaton.toNA.Tr s true t := by
    subst s
    simp [automaton]
  exact (notStep _ _ hs (r.edge 0).property).elim

private def infiniteWord : ωSequence Bool := ⟨fun i ↦ decide (2 ≤ i)⟩

private def infiniteStates : ωSequence (Fin 3) :=
  ⟨fun i ↦ if i < 2 then 0 else if i = 2 then 1 else 2⟩

private theorem infiniteStates_eq_two {i : ℕ} (hi : 3 ≤ i) : infiniteStates i = 2 := by
  change (if i < 2 then 0 else if i = 2 then 1 else 2) = 2
  split
  · omega
  · split
    · omega
    · rfl

private def infiniteRun : automaton.InfiniteRun infiniteWord where
  states := infiniteStates
  run := {
    start := rfl
    trans := by
      intro i
      obtain rfl | rfl | rfl | hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
      · exact step00
      · exact step01
      · exact step12
      · have ha : infiniteWord i = true := decide_eq_true (by omega : 2 ≤ i)
        rw [ha, infiniteStates_eq_two hi, infiniteStates_eq_two (by omega : 3 ≤ i + 1)]
        exact step22 }

-- The run really is infinite; its tail remains at the third state with weight zero.
example : Summable infiniteRun.term := infiniteRun.summable_term

example : infiniteRun.value = 3 / 2 := by
  rw [MultiDiscountedSum.InfiniteRun.value, tsum_eq_sum (s := Finset.range 3)]
  · simp only [MultiDiscountedSum.InfiniteRun.term, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.prod_range_succ, Finset.prod_range_zero, zero_add, one_mul]
    change ((1 : ℚ) : ℝ) * 1 + ((1 / 2 : ℚ) : ℝ) * ((3 : ℚ) : ℝ)⁻¹ +
      ((2 : ℚ) : ℝ) * (((3 : ℚ) : ℝ)⁻¹ * ((2 : ℚ) : ℝ)⁻¹) = _
    norm_num
  · intro i hi
    have h : 3 ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    have he : (infiniteRun.edge i).val.1 = 2 := infiniteStates_eq_two h
    have hw : automaton.weight (infiniteRun.edge i) = 0 := by
      change (if (infiniteRun.edge i).val.1 = 0 then
        (if (infiniteRun.edge i).val.2.2 = 0 then 1 else 1 / 2) else
        if (infiniteRun.edge i).val.1 = 1 then 2 else 0 : ℚ) = 0
      simp [he]
    simp [MultiDiscountedSum.InfiniteRun.term, hw]

example : automaton.IsIntegral := by
  intro e
  dsimp [automaton]
  split <;> split <;> exact ⟨_, rfl⟩

example : ¬ automaton.IsDeterministic := by
  rintro ⟨_, h⟩
  exact (by decide : (0 : Fin 3) ≠ 1) (h 0 false 0 1 step00 step01)

example : automaton.ContainsNonStrictly automaton .finite := fun _ ↦ le_rfl

example : automaton.Equivalent automaton .infinite := fun _ ↦ rfl

end MultiDiscountedSumTest
