/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SmithFretwell
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checks for the Smith–Fretwell optimal offspring size -/

open Domains.Biology.Ecology.SmithFretwell
open Set

-- Offspring fitness `f(s) = (s - 1)(4 - s)`. For every `s > 0`,
-- `f(s) / s = 5 - s - 4 / s ≤ 1 = f(2) / 2`, since `s - f(s) = (s - 2)²`.
private noncomputable def quadFitness (s : ℝ) : ℝ := (s - 1) * (4 - s)

-- With budget `R = 3`, the size `s* = 2` maximizes parental fitness over all `s > 0`, through
-- `isMaxOn_iff_div` and the bound on `f(s) / s`.
private lemma quadFitness_isMax_three :
    ∀ s : ℝ, 0 < s → parentalFitness 3 quadFitness s ≤ parentalFitness 3 quadFitness 2 := by
  rw [isMaxOn_iff_div 3 (by norm_num) quadFitness 2 (by norm_num)]
  intro s hs
  rw [div_le_div_iff₀ hs (by norm_num)]
  simp only [quadFitness]
  nlinarith [sq_nonneg (s - 2)]

-- The parental fitness at the optimum is `W(2) = (3 / 2) f(2) = 3`.
example : parentalFitness 3 quadFitness 2 = 3 := by
  norm_num [parentalFitness, quadFitness]

-- The optimal size is the same for the budget `R = 7`: `isMaxOn_iff_div` both ways.
example :
    ∀ s : ℝ, 0 < s → parentalFitness 7 quadFitness s ≤ parentalFitness 7 quadFitness 2 :=
  (isMaxOn_iff_div 7 (by norm_num) quadFitness 2 (by norm_num)).2
    ((isMaxOn_iff_div 3 (by norm_num) quadFitness 2 (by norm_num)).1 quadFitness_isMax_three)

-- `f(s) = (s - 1)(4 - s)` has derivative `f'(s) = 5 - 2 s` at every real `s`.
private lemma quadFitness_hasDerivAt (s : ℝ) : HasDerivAt quadFitness (5 - 2 * s) s := by
  have h : HasDerivAt (fun x : ℝ => (x - 1) * (4 - x)) (1 * (4 - s) + (s - 1) * -1) s :=
    ((hasDerivAt_id' s).sub_const 1).fun_mul ((hasDerivAt_id' s).const_sub 4)
  rw [show 5 - 2 * s = 1 * (4 - s) + (s - 1) * -1 by ring]
  exact h

-- The tangency condition at `s* = 2`: `f'(2) = f(2) / 2 = 1`, by `deriv_eq_div_of_isMaxOn`.
example : deriv quadFitness 2 = 1 := by
  rw [deriv_eq_div_of_isMaxOn 3 (by norm_num) quadFitness 2 (by norm_num)
    quadFitness_isMax_three (quadFitness_hasDerivAt 2).differentiableAt]
  norm_num [quadFitness]

-- ... which agrees with `f'(2) = 5 - 2 · 2 = 1` computed directly.
example : deriv quadFitness 2 = 1 := by
  rw [(quadFitness_hasDerivAt 2).deriv]
  norm_num

-- `R > 0` is needed in `isMaxOn_iff_div`: with `R = 0`, parental fitness vanishes, so `s* = 1`
-- maximizes it over all `s > 0`, but `f(1) / 1 = 0 < 1 = f(2) / 2`.
example : (∀ s : ℝ, 0 < s → parentalFitness 0 quadFitness s ≤ parentalFitness 0 quadFitness 1) ∧
    ¬ ∀ s : ℝ, 0 < s → quadFitness s / s ≤ quadFitness 1 / 1 := by
  refine ⟨fun s _ => by simp [parentalFitness], fun h => ?_⟩
  have h2 := h 2 (by norm_num)
  norm_num [quadFitness] at h2

-- Offspring fitness `g(s) = min (s - 1) 1`, with a kink at `s = 2`. For every `s > 0`,
-- `g(s) / s ≤ 1 / 2 = g(2) / 2`.
private noncomputable def kinkFitness (s : ℝ) : ℝ := min (s - 1) 1

-- With budget `R = 1`, the size `s* = 2` maximizes parental fitness over all `s > 0`.
private lemma kinkFitness_isMax_one :
    ∀ s : ℝ, 0 < s → parentalFitness 1 kinkFitness s ≤ parentalFitness 1 kinkFitness 2 := by
  rw [isMaxOn_iff_div 1 one_pos kinkFitness 2 (by norm_num)]
  intro s hs
  rw [div_le_div_iff₀ hs (by norm_num)]
  simp only [kinkFitness]
  rcases le_total s 2 with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by norm_num)]
    linarith
  · rw [min_eq_right (by linarith), min_eq_right (by norm_num)]
    linarith

-- `g` is not differentiable at `s* = 2`: its one-sided derivatives there are `1` and `0`.
private lemma not_differentiableAt_kinkFitness : ¬ DifferentiableAt ℝ kinkFitness 2 := by
  intro hd
  have h := hd.hasDerivAt
  have hleft : HasDerivWithinAt kinkFitness 1 (Iic 2) 2 := by
    refine ((hasDerivAt_id' (2 : ℝ)).sub_const 1).hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · exact min_eq_left (by linarith [mem_Iic.mp hs])
    · norm_num [kinkFitness]
  have hright : HasDerivWithinAt kinkFitness 0 (Ici 2) 2 := by
    refine (hasDerivWithinAt_const (2 : ℝ) (Ici 2) (1 : ℝ)).congr (fun s hs => ?_) ?_
    · exact min_eq_right (by linarith [mem_Ici.mp hs])
    · norm_num [kinkFitness]
  have h1 := (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _ h.hasDerivWithinAt hleft
  have h0 := (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ h.hasDerivWithinAt hright
  linarith

-- Differentiability at `s*` is needed in `deriv_eq_div_of_isMaxOn`: with `R = 1`, the size
-- `s* = 2` maximizes the parental fitness of `g` over all `s > 0`, but `deriv g 2 = 0` (the value
-- of `deriv` where `g` is not differentiable) differs from `g(2) / 2 = 1 / 2`.
example : (∀ s : ℝ, 0 < s → parentalFitness 1 kinkFitness s ≤ parentalFitness 1 kinkFitness 2) ∧
    deriv kinkFitness 2 ≠ kinkFitness 2 / 2 := by
  refine ⟨kinkFitness_isMax_one, ?_⟩
  rw [deriv_zero_of_not_differentiableAt not_differentiableAt_kinkFitness]
  norm_num [kinkFitness]
