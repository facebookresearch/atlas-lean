/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Data.Fintype.Card

/-!
# Finite-state safety lasso witnesses

When a deterministic run repeats a state, it can repeat the inputs between the
visits. The resulting run preserves all state and step constraints checked on the
original prefix through the loop, provided the constraints do not depend on time.
With finitely many states, a safe run gives a prefix and nonempty cycle whose total
length is at most the state count. The input type can be infinite.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Keep indices before `start`, and thereafter repeat the next `period` indices. -/
def lassoIndex (start period n : ℕ) : ℕ :=
  if n < start then n else start + (n - start) % period

theorem lassoIndex_lt (start period n : ℕ) (positive : 0 < period) :
    lassoIndex start period n < start + period := by
  unfold lassoIndex
  split
  · omega
  · have := Nat.mod_lt (n - start) positive
    omega

theorem lassoIndex_add_period (start period n : ℕ) (after : start ≤ n) :
    lassoIndex start period (n + period) = lassoIndex start period n := by
  have next : start ≤ n + period := by omega
  have offset : n + period - start = (n - start) + period := by omega
  simp only [lassoIndex, ite_eq_right (Nat.not_lt.mpr after),
    ite_eq_right (Nat.not_lt.mpr next), offset, Nat.add_mod_right]

private theorem lassoIndex_succ (start period n : ℕ) (positive : 0 < period) :
    lassoIndex start period (n + 1) = lassoIndex start period n + 1 ∨
      (lassoIndex start period n + 1 = start + period ∧
        lassoIndex start period (n + 1) = start) := by
  by_cases before : n < start
  · left
    by_cases next : n + 1 < start
    · simp [lassoIndex, before, next]
    · have boundary : n + 1 = start := by omega
      simp [lassoIndex, before, boundary]
  · have next : ¬ n + 1 < start := by omega
    have offset : n + 1 - start = (n - start) + 1 := by omega
    simp only [lassoIndex, ite_eq_right before, ite_eq_right next, offset]
    rw [← Nat.mod_add_mod (n - start) period 1]
    have bound := Nat.mod_lt (n - start) positive
    by_cases interior : (n - start) % period + 1 < period
    · left
      rw [Nat.mod_eq_of_lt interior, Nat.add_assoc]
    · right
      have boundary : (n - start) % period + 1 = period := by omega
      exact ⟨by omega, by rw [boundary, Nat.mod_self, Nat.add_zero]⟩

/-- Splicing the input after a repeated state also splices the state run by the same index map. -/
theorem trajectory_lasso (S : Cslib.FLTS X U) (x : X) (input : ℕ → U) (start period : ℕ)
    (positive : 0 < period)
    (returns : trajectory S x input (start + period) = trajectory S x input start) :
    trajectory S x (input ∘ lassoIndex start period) =
      trajectory S x input ∘ lassoIndex start period := by
  symm
  apply eq_trajectory_of_recurrence S x (input ∘ lassoIndex start period)
  · have zero : lassoIndex start period 0 = 0 := by
      rcases Nat.eq_zero_or_pos start with rfl | h
      · simp [lassoIndex]
      · simp [lassoIndex, h]
    exact (congrArg (trajectory S x input) zero).trans (trajectory_zero S x input)
  · intro n
    simp only [Function.comp_apply]
    rcases lassoIndex_succ start period n positive with step | ⟨last, wrap⟩
    · rw [step, trajectory_succ S x input]
    · have step := trajectory_succ S x input (lassoIndex start period n)
      rw [last, returns] at step
      rw [wrap]
      exact step

/-- Only the original steps before the return are checked. The spliced run is safe and
permitted forever, even when the original input has an unsafe continuation. -/
theorem safe_lasso_of_loop (S : Cslib.FLTS X U) (x : X) (input : ℕ → U)
    (safe : X → Prop) (permit : X → U → Prop) (start period : ℕ) (positive : 0 < period)
    (returns : trajectory S x input (start + period) = trajectory S x input start)
    (good : ∀ n < start + period,
      safe (trajectory S x input n) ∧ permit (trajectory S x input n) (input n)) :
    ∀ n, let loopInput := input ∘ lassoIndex start period
      let y := trajectory S x loopInput n
      safe y ∧ permit y (loopInput n) := by
  intro n
  simpa only [trajectory_lasso S x input start period positive returns, Function.comp_apply]
    using good (lassoIndex start period n) (lassoIndex_lt start period n positive)

/-- An infinite safe, permitted run has a lasso witness whose first return is no later than
the state count. Both inputs and states repeat from the indicated start of the cycle.
No minimality of the cycle or the initial prefix is asserted. -/
theorem exists_boundedSafetyLasso [Fintype X] (S : Cslib.FLTS X U) (x : X)
    (safe : X → Prop) (permit : X → U → Prop)
    (viable : ∃ input : ℕ → U, ∀ n,
      safe (trajectory S x input n) ∧ permit (trajectory S x input n) (input n)) :
    ∃ (start period : ℕ) (input : ℕ → U), 0 < period ∧ start + period ≤ Fintype.card X ∧
      (∀ n, safe (trajectory S x input n) ∧ permit (trajectory S x input n) (input n)) ∧
      ∀ n, start ≤ n → input (n + period) = input n ∧
        trajectory S x input (n + period) = trajectory S x input n := by
  obtain ⟨input, every⟩ := viable
  let run := trajectory S x input
  let f (i : Fin (Fintype.card X + 1)) := run i.val
  have collision : ∃ i j : Fin (Fintype.card X + 1), i.val < j.val ∧ f i = f j := by
    by_contra none
    have inj : Function.Injective f := by
      intro i j same
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (none ⟨i, j, h, same⟩)
      · exact h
      · exact False.elim (none ⟨j, i, h, same.symm⟩)
    have count := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at count
    omega
  obtain ⟨i, j, increasing, repeated⟩ := collision
  let p := j.val - i.val
  have positive : 0 < p := by omega
  have endIndex : i.val + p = j.val := by omega
  have bound : i.val + p ≤ Fintype.card X := by rw [endIndex]; exact Nat.le_of_lt_succ j.isLt
  have returns : trajectory S x input (i.val + p) = trajectory S x input i.val := by
    rw [endIndex]
    exact repeated.symm
  let newInput := input ∘ lassoIndex i.val p
  refine ⟨i.val, p, newInput, positive, bound,
    safe_lasso_of_loop S x input safe permit i.val p positive returns (fun n _ => every n), ?_⟩
  intro n after
  have same := lassoIndex_add_period i.val p n after
  refine ⟨congrArg input same, ?_⟩
  rw [show trajectory S x newInput = run ∘ lassoIndex i.val p from
    trajectory_lasso S x input i.val p positive returns]
  exact congrArg run same

end ControlTheory
