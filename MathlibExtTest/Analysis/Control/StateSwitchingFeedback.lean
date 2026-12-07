/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.StateSwitchingFeedback
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Control

private theorem min'_image_eq {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin (k + 1))
    (h : ∀ j, f i ≤ f j) :
    (Finset.univ.image f).min' (Finset.univ_nonempty.image f) = f i :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    (Finset.le_min' _ _ _ fun _ hj => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
      exact h j)

private theorem max'_image_eq {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin (k + 1))
    (h : ∀ j, f j ≤ f i) :
    (Finset.univ.image f).max' (Finset.univ_nonempty.image f) = f i :=
  le_antisymm
    (Finset.max'_le _ _ _ fun _ hj => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
      exact h j)
    (Finset.le_max' _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))

private theorem estimate_eq_of_le {n : ℕ} (y : Fin (n + 2) → ℝ) (u : Fin (n + 1) → ℝ)
    (i : Fin (n + 1))
    (h : ∀ j : Fin (n + 1),
      toLex (|y (Fin.last (n + 1)) - y i.castSucc|, i) ≤
        toLex (|y (Fin.last (n + 1)) - y j.castSucc|, j)) :
    nearestNeighborEstimate y u = y i.succ - u i := by
  let key (j : Fin (n + 1)) : ℝ ×ₗ Fin (n + 1) := toLex (|y (Fin.last (n + 1)) - y j.castSucc|, j)
  have hi : key i ∈ Finset.univ.image key := Finset.mem_image_of_mem key (Finset.mem_univ i)
  have hmin : (Finset.univ.image key).min' (Finset.univ_nonempty.image key) = key i :=
    le_antisymm (Finset.min'_le _ _ hi) (Finset.le_min' _ _ _ fun _ hj => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
      exact h j)
  change y (ofLex ((Finset.univ.image key).min' (Finset.univ_nonempty.image key))).2.succ - _ = _
  simp only [hmin, key, ofLex_toLex]

-- The first control is zero also when its time is written as the value of `0 : Fin (k + 1)`.
private theorem feedback_val_zero (ε : ℝ) (r : ℕ → ℝ) {k : ℕ}
    (y : Fin (((0 : Fin (k + 1)) : ℕ) + 1) → ℝ) :
    stateSwitchingFeedback ε r ((0 : Fin (k + 1)) : ℕ) y = 0 :=
  stateSwitchingFeedback_zero ε r y

-- The law starts from zero, whatever the first observation, threshold and reference.
example (ε : ℝ) (r : ℕ → ℝ) : stateSwitchingFeedback ε r 0 ![3] = 0 :=
  stateSwitchingFeedback_zero ε r _

-- At t = 1 the distance 3 exceeds ε = 1: the input is -(7 - 0) plus the midpoint 11/2 of the
-- observed range, and the reference value is ignored.
example : stateSwitchingFeedback 1 (fun _ => 100) 1 ![4, 7] = -3 / 2 := by
  rw [stateSwitchingFeedback_succ]
  dsimp only
  rw [estimate_eq_of_le _ _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl),
    min'_image_eq _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl),
    min'_image_eq _ (0 : Fin 2) (fun j => by fin_cases j <;> norm_num),
    max'_image_eq _ (1 : Fin 2) (fun j => by fin_cases j <;> norm_num)]
  rw [feedback_val_zero]
  norm_num [Fin.last]

-- Equality selects the reference branch: with ε = 3 = d, the input is -7 + r 2 = -5.
example : stateSwitchingFeedback 3 (fun t => t) 1 ![4, 7] = -5 := by
  rw [stateSwitchingFeedback_succ]
  dsimp only
  rw [estimate_eq_of_le _ _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl),
    min'_image_eq _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl)]
  rw [feedback_val_zero]
  norm_num [Fin.last]

-- At t = 2 the nearest earlier observation is y₁ = 7, so the estimate uses the past control
-- u₁ = -3/2 that the law computed on the prefix (4, 7). The distance 1 does not exceed
-- ε = 1, so the input is -(6 + 3/2) + r 3 = -15/2.
example : stateSwitchingFeedback 1 (fun _ => 0) 2 ![4, 7, 6] = -15 / 2 := by
  have h₁ : stateSwitchingFeedback 1 (fun _ => 0) 1 ![4, 7] = -3 / 2 := by
    rw [stateSwitchingFeedback_succ]
    dsimp only
    rw [estimate_eq_of_le _ _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl),
      min'_image_eq _ (0 : Fin 1) (fun j => by fin_cases j; exact le_rfl),
      min'_image_eq _ (0 : Fin 2) (fun j => by fin_cases j <;> norm_num),
      max'_image_eq _ (1 : Fin 2) (fun j => by fin_cases j <;> norm_num)]
    rw [feedback_val_zero]
    norm_num [Fin.last]
  rw [stateSwitchingFeedback_succ]
  dsimp only
  rw [estimate_eq_of_le _ _ (1 : Fin 2) (fun j => by
      fin_cases j
      · change toLex (|(6 : ℝ) - 7|, (1 : Fin 2)) ≤ toLex (|(6 : ℝ) - 4|, (0 : Fin 2))
        norm_num [Prod.Lex.toLex_le_toLex]
      · exact le_rfl),
    min'_image_eq _ (1 : Fin 2) (fun j => by fin_cases j <;> norm_num [Fin.last])]
  have hu : stateSwitchingFeedback 1 (fun _ => 0) (1 : Fin 2).val
      (fun j : Fin ((1 : Fin 2).val + 1) => (![4, 7, 6] : Fin 3 → ℝ) (Fin.castLE (by omega) j)) =
      -3 / 2 := by
    rw [← h₁]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hu]
  norm_num [Fin.last]
