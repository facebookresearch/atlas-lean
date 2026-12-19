/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThresholdSetWalkDuality
import Mathlib.Tactic

/-! # Common-threshold inclusion is not independent inclusion

Source: the chain tested here is the evolving-set process of B. Morris and Y. Peres,
*Evolving sets, mixing and heat kernel bounds* (2005), and of D. A. Levin, Y. Peres and
E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Chapter 17. The two-state values
are computed here. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.4.2 p. 36 and §4.1 p. 88 give row-walk and cut-flow context. -/

open Finset Matrix MathlibExt.Probability.ThresholdSetWalk

private noncomputable def P : Matrix Bool Bool ℝ := fun x y ↦
  if x then (if y then 3 / 4 else 1 / 4) else 1 / 2
private noncomputable def w (x : Bool) : ℝ := if x then 2 / 3 else 1 / 3
private lemma row : P ∈ rowStochastic ℝ Bool := by
  rw [mem_rowStochastic_iff_sum]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j <;> norm_num [P]
  · cases i <;> norm_num [P]
private lemma pos (y : Bool) : 0 < w y := by cases y <;> norm_num [w]
private lemma stat : w ᵥ* P = w := by funext y; cases y <;> norm_num [vecMul, dotProduct, P, w]

private noncomputable abbrev r := score P w {false}
private lemma scores (y : Bool) : r y = if y then 1 / 4 else 1 / 2 := by
  cases y <;> norm_num [r, score, P, w]
private lemma box (y : Bool) : r y ∈ Set.Icc 0 1 := by
  rw [scores]; cases y <;> constructor <;> norm_num

private lemma full : draw r univ = 1 / 4 := by
  have h := joint r box false true
  have onlyFull : (univ.filter fun T : Finset Bool ↦ false ∈ T ∧ true ∈ T) = {univ} := by
    decide +kernel
  rw [onlyFull, sum_singleton, scores, scores] at h; norm_num at h; exact h

example : draw r univ = 1 / 4 ∧ r false * r true = 1 / 8 := by
  exact ⟨full, by norm_num [scores]⟩

example : biased P w {false} univ = 3 / 4 := by
  simp only [biased, singleton_ne_empty, ite_false]; rw [full]; norm_num [w]

example : 1 - P false true / w true = 1 - biased P w {false} univ := by
  have b : biased P w {false} univ = 3 / 4 := by
    simp only [biased, singleton_ne_empty, ite_false]; rw [full]; norm_num [w]
  rw [b]; norm_num [P, w]

example : 1 - (P ^ 5) false true / w true ≤ 1 - (biased P w ^ 5) {false} univ :=
  (separation P w row pos stat (by norm_num [w]) 5 false true).2
