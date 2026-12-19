/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CrossRosterExitInverse
import Mathlib.Tactic

open MathlibExt.GameTheory.CrossRosterExitInverse

example : exitRate (fun _ : Fin 2 => 1 / 4) ![2, 3] 1=17 / 48 := by
  norm_num [exitRate, Fin.sum_univ_succ]

-- The two challengers on the right have different strengths and different exit
-- probabilities. Their separate readings leave exactly two possible left strengths.
example (X : Fin 1 → ℝ) (Y : Fin 2 → ℝ) (xp : ∀ i, 0 < X i) (yp : ∀ j, 0 < Y j)
    (budget : (∑ i, (6 / 13 : ℝ) / X i) + (∑ j, (![1 / 13, 6 / 13] j : ℝ) / Y j) = 1)
    (left : ∀ i, exitRate (fun j => (![1 / 13, 6 / 13] j : ℝ) / Y j) Y (X i) = 1 / 4)
    (right : ∀ j, exitRate (fun i => (6 / 13 : ℝ) / X i) X (Y j) = ![3 / 10, 1 / 5] j) :
    X 0 = 10 / 13 ∨ X 0 = 15 / 13 := by
  let p := fun _ : Fin 1 => (6 / 13 : ℝ)
  let x := fun _ : Fin 1 => (10 / 13 : ℝ)
  let r : Fin 2 → ℝ := ![1 / 13, 6 / 13]
  let y : Fin 2 → ℝ := ![10 / 13, 20 / 13]
  have spread : (∃ i i', x i ≠ x i') ∨ ∃ j j', y j ≠ y j' :=
    Or.inr ⟨0, 1, by norm_num [y]⟩
  have h := recover p x r y spread (fun _ => by norm_num [p])
    (fun j => by fin_cases j <;> norm_num [r]) (fun _ => by norm_num [x])
    (fun j => by fin_cases j <;> norm_num [y])
    (by norm_num [p, r, Fin.sum_univ_succ]) (by norm_num [p, r, x, y, Fin.sum_univ_succ])
  obtain ⟨t, _, _, only, _, fiber⟩ := h.2
  have shift : (5 / 13 : ℝ) = t := by
    apply only
    · exact ⟨fun _ => by norm_num [x], fun j => by fin_cases j <;> norm_num [y]⟩
    · norm_num [p, x, r, y, Fin.sum_univ_succ]
  have le i : exitRate (fun j => r j / Y j) Y (X i) = exitRate (fun j => r j / y j) y (x i) := by
    rw [show exitRate (fun j => r j / Y j) Y (X i) = 1 / 4 from left i]
    norm_num [exitRate, r, y, x, Fin.sum_univ_succ]
  have ri j : exitRate (fun i => p i / X i) X (Y j) = exitRate (fun i => p i / x i) x (y j) := by
    rw [show exitRate (fun i => p i / X i) X (Y j) = ![3 / 10, 1 / 5] j from right j]
    fin_cases j <;> norm_num [exitRate, p, x, y, Fin.sum_univ_succ]
  rcases (fiber X Y).mp ⟨xp, yp, budget, le, ri⟩ with original | shifted
  · left; exact congrFun original.1 0
  · right; rw [shifted.1, ← shift]; norm_num [x]
