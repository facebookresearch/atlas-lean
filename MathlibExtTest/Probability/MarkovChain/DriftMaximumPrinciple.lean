/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.DriftMaximumPrinciple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the maximum principle under a drift condition

The walk on `ℕ` that moves from `x ≥ 1` to `x + 1` or to `x - 1`, with `o = 0` and the level
`L x = x`.

* With weights `1/2, 1/2` every hypothesis holds, and the theorem shows that a bounded function
  that vanishes at `0` and is the average of its two neighbours at every `x ≥ 1` is `0`.
* Each hypothesis is needed: `g x = x` satisfies all the others but is not bounded above; with
  weights `2/3, 1/3` the level drifts up by `1/3` at every state, and `g x = 1 - (1/2)^x`
  satisfies all the other hypotheses; a walk that stays put has no move that lowers the level,
  and the indicator of `x ≥ 1` satisfies all the other hypotheses. In each case `g 1 > 0`.
-/

open ProbabilityTheory

namespace MathlibExtTest.Probability.MarkovChain.DriftMaximumPrinciple

-- The two moves of the walk from `x`: up to `x + 1`, and down to `x - 1`.
def walkNext (x : ℕ) : Fin 2 → ℕ := ![x + 1, x - 1]

-- The weights `1/2, 1/2` of the symmetric walk.
noncomputable def symW (_ : ℕ) : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- The weights `2/3, 1/3` of the walk biased upward.
noncomputable def upW (_ : ℕ) : Fin 2 → ℝ := ![2 / 3, 1 / 3]

theorem finite_le (n : ℕ) : {x : ℕ | (fun y : ℕ => y) x ≤ n}.Finite := Set.finite_Iic n

theorem sum_two {f : Fin 2 → ℝ} : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f

theorem cast_sub_one {x : ℕ} (hx : x ≠ 0) : ((x - 1 : ℕ) : ℝ) = x - 1 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hx), Nat.cast_one]

theorem symW_nonneg : ∀ x i, 0 ≤ symW x i := fun x i => by
  fin_cases i <;> norm_num [symW]

theorem symW_sum : ∀ x, x ≠ 0 → ∑ i, symW x i = 1 := fun x _ => by
  rw [sum_two]; norm_num [symW]

theorem down : ∀ (w : ℕ → Fin 2 → ℝ), (∀ x, 0 < w x 1) →
    ∀ x, x ≠ 0 → ∃ i, 0 < w x i ∧ (fun y : ℕ => y) (walkNext x i) < (fun y : ℕ => y) x :=
  fun w hw x hx => ⟨1, hw x, by simp [walkNext]; omega⟩

theorem symW_mean {x : ℕ} (hx : x ≠ 0) : ∑ i, symW x i * (walkNext x i : ℝ) = x := by
  rw [sum_two]
  simp only [symW, walkNext, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    cast_sub_one hx]
  push_cast
  ring

theorem symW_drift : ∀ x, x ≠ 0 → 0 ≤ x →
    ∑ i, symW x i * ((fun y : ℕ => y) (walkNext x i) : ℝ) ≤ ((fun y : ℕ => y) x : ℝ) :=
  fun _ hx _ => (symW_mean hx).le

/-- For the symmetric walk, a function bounded by `1` in absolute value that vanishes at `0` and is
the average of its two neighbours at every `x ≥ 1` is `0`: apply the theorem to `g` and `-g`. -/
example (g : ℕ → ℝ) (hb : ∀ x, |g x| ≤ 1) (h0 : g 0 = 0)
    (hh : ∀ x, x ≠ 0 → g x = (g (x + 1) + g (x - 1)) / 2) (x : ℕ) : g x = 0 := by
  have hmean : ∀ f : ℕ → ℝ, (∀ x, x ≠ 0 → f x = (f (x + 1) + f (x - 1)) / 2) →
      ∀ x, x ≠ 0 → f x ≤ ∑ i, symW x i * f (walkNext x i) := fun f hf x hx => by
    rw [sum_two, hf x hx]
    simp only [symW, walkNext, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hle := le_zero_of_le_average_of_drift symW_nonneg symW_sum finite_le
    (down symW (fun _ => by norm_num [symW])) (m := 0) symW_drift
    (fun y => (abs_le.1 (hb y)).2) h0.le (hmean g hh) x
  have hge := le_zero_of_le_average_of_drift (g := fun y => -g y) (B := 1) symW_nonneg symW_sum
    finite_le
    (down symW (fun _ => by norm_num [symW])) (m := 0) symW_drift
    (fun y => by linarith [(abs_le.1 (hb y)).1]) (by rw [h0, neg_zero])
    (hmean (fun y => -g y) fun y hy => by rw [hh y hy]; ring) x
  linarith

/-- **Boundedness is needed.** For the symmetric walk, `g x = x` has the sub-mean property at
every `x ≥ 1` and `g 0 = 0`, but it is not bounded above, and `g 1 = 1 > 0`. -/
example : (∀ x : ℕ, x ≠ 0 → (x : ℝ) ≤ ∑ i, symW x i * (walkNext x i : ℝ)) ∧
    ¬ ((1 : ℕ) : ℝ) ≤ 0 ∧ ¬ ∃ B : ℝ, ∀ x : ℕ, (x : ℝ) ≤ B := by
  refine ⟨fun x hx => (symW_mean hx).ge, by norm_num, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  linarith [hB n]

/-- **The drift condition is needed.** For the walk with weights `2/3, 1/3`, the level grows in
mean by `1/3` at every `x ≥ 1`, while every other hypothesis holds for
`g x = 1 - (1/2)^x`: it is bounded above by `1`, `g 0 = 0`, and `g x` equals the weighted mean
`(2/3) g (x + 1) + (1/3) g (x - 1)` at every `x ≥ 1`; but `g 1 = 1/2 > 0`. -/
example :
    (∀ x : ℕ, ∀ i, 0 ≤ upW x i) ∧ (∀ x : ℕ, x ≠ 0 → ∑ i, upW x i = 1) ∧
    (∀ x : ℕ, x ≠ 0 → ∑ i, upW x i * (walkNext x i : ℝ) = x + 1 / 3) ∧
    (∀ x : ℕ, (1 : ℝ) - (1 / 2) ^ x ≤ 1) ∧ (1 : ℝ) - (1 / 2) ^ 0 ≤ 0 ∧
    (∀ x : ℕ, x ≠ 0 → (1 : ℝ) - (1 / 2) ^ x ≤
      ∑ i, upW x i * ((1 : ℝ) - (1 / 2) ^ walkNext x i)) ∧
    ¬ (1 : ℝ) - (1 / 2) ^ 1 ≤ 0 := by
  refine ⟨fun x i => by fin_cases i <;> norm_num [upW], fun x _ => by rw [sum_two]; norm_num [upW],
    fun x hx => ?_, fun x => ?_, by norm_num, fun x hx => ?_, by norm_num⟩
  · rw [sum_two]
    simp only [upW, walkNext, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      cast_sub_one hx]
    push_cast
    ring
  · have : (0 : ℝ) ≤ (1 / 2) ^ x := by positivity
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    rw [sum_two]
    simp only [upW, walkNext, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.add_sub_cancel]
    ring_nf
    rfl

-- The walk that stays put: one move, `x ↦ x`, of weight `1`.
def stayNext (x : ℕ) : Fin 1 → ℕ := fun _ => x

noncomputable def stayW (_ : ℕ) : Fin 1 → ℝ := fun _ => 1

-- The indicator of `x ≥ 1`.
noncomputable def ind (x : ℕ) : ℝ := if x = 0 then 0 else 1

/-- **The descent hypothesis is needed.** For the walk that stays put, no move lowers the level at
`1`, while the weights sum to `1`, the level does not grow in mean at any state, and the indicator
`g` of `x ≥ 1` is bounded above by `1`, vanishes at `0` and equals its mean `1 · g x` at every
`x ≥ 1`; but `g 1 = 1 > 0`. -/
example :
    ¬ (∃ i, 0 < stayW 1 i ∧ stayNext 1 i < 1) ∧ (∀ x, x ≠ 0 → ∑ i, stayW x i = 1) ∧
    (∀ x, x ≠ 0 → ∑ i, stayW x i * (stayNext x i : ℝ) ≤ x) ∧ (∀ x, ind x ≤ 1) ∧ ind 0 ≤ 0 ∧
    (∀ x, x ≠ 0 → ind x ≤ ∑ i, stayW x i * ind (stayNext x i)) ∧ ¬ ind 1 ≤ 0 := by
  refine ⟨fun ⟨i, _, hi⟩ => by simp [stayNext] at hi, fun x _ => by simp [stayW],
    fun x _ => by simp [stayW, stayNext], fun x => ?_, by simp [ind],
    fun x _ => by simp [stayW, stayNext], by simp [ind]⟩
  simp only [ind]
  split_ifs <;> norm_num

end MathlibExtTest.Probability.MarkovChain.DriftMaximumPrinciple
