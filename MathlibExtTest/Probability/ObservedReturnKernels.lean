/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ObservedReturnKernels
import Mathlib.Tactic

/-! # A hidden detour with a holding loop

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.4.2 pp. 35–36 gives the visit/row-walk context. The positive-return
probabilities and conditional stationary law of this three-state chain are calculated here. -/

open Matrix Finset MathlibExt.Probability.ObservedReturn

private abbrev S := Bool ⊕ Unit
private noncomputable def P : Matrix S S ℝ
  | .inl false, .inl false => 1 / 2
  | .inl true, .inl true => 3 / 4
  | .inl _, .inl _ => 0
  | .inl false, .inr _ => 1 / 2
  | .inl true, .inr _ => 1 / 4
  | .inr _, .inl false => 1 / 8
  | .inr _, .inl true => 3 / 8
  | .inr _, .inr _ => 1 / 2
private noncomputable def measure3 : S → ℝ :=
  Sum.elim (fun b ↦ if b then 6 / 11 else 1 / 11) (fun _ ↦ 4 / 11)
private lemma rows : P ∈ rowStochastic ℝ S := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; cases i <;> cases j <;> (try casesm* Bool) <;> norm_num [P]
  · intro i; cases i <;> (try casesm* Bool) <;> norm_num [P, Fintype.sum_sum_type]
private lemma esc : Escapes P := by
  intro x; use 1; norm_num [P, Matrix.toBlocks₂₂, Matrix.submatrix]

-- Direct false→true is impossible. Removing the hidden column and renormalizing would give zero.
example : P (.inl false) (.inl true) = 0 ∧ observed P false true = 3 / 8 ∧
    observed P true false = 1 / 16 ∧ observed P false false = 5 / 8 := by
  norm_num [single P rows (by norm_num [P]), P]

example : let u (b : Bool) : ℝ := if b then 6 / 7 else 1 / 7
    u ᵥ* observed P = u := by
  have h := stationary P rows esc measure3
    (by intro i; cases i <;> (try casesm* Bool) <;> norm_num [measure3])
    (by norm_num [measure3, Fintype.sum_sum_type]) (by
      funext j; cases j <;> (try casesm* Bool) <;>
        norm_num [vecMul, dotProduct, P, measure3, Fintype.sum_sum_type])
    (by norm_num [measure3])
  have eq : (fun i : Bool ↦ measure3 (.inl i) / ∑ k : Bool, measure3 (.inl k)) =
      (fun b ↦ if b then 6 / 7 else 1 / 7) := by funext b; cases b <;> norm_num [measure3]
  exact eq ▸ h.2.2

-- Escape need not occur after one hidden step: the first hidden state must traverse the second.
private def delayed : Matrix (Unit ⊕ Bool) (Unit ⊕ Bool) ℝ
  | .inr false, .inr true | .inr true, .inl _ | .inl _, .inr false => 1
  | _, _ => 0
example : Escapes delayed ∧ (∑ y, delayed.toBlocks₂₂ false y) = 1 := by
  constructor
  · intro x; use 2; cases x <;>
      norm_num [sq, Matrix.mul_apply, Matrix.toBlocks₂₂, submatrix, delayed]
  · norm_num [Matrix.toBlocks₂₂, submatrix, delayed]

-- The delayed-escape chain with a one-step self-return at the observed state: the observed
-- kernel counts the direct step `1 / 2` and the excursion through both hidden states.
private noncomputable def delayedLoop : Matrix (Unit ⊕ Bool) (Unit ⊕ Bool) ℝ
  | .inl _, .inl _ => 1 / 2
  | .inl _, .inr false => 1 / 2
  | .inr false, .inr true | .inr true, .inl _ => 1
  | _, _ => 0

private lemma delayedLoop_rows : delayedLoop ∈ rowStochastic ℝ _ := by
  rw [mem_rowStochastic_iff_sum]; constructor
  · intro i j; rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;> norm_num [delayedLoop]
  · intro i; rcases i with _ | (_ | _) <;> norm_num [delayedLoop, Fintype.sum_sum_type]

private lemma delayedLoop_esc : Escapes delayedLoop := by
  intro x; use 2; cases x <;>
    norm_num [sq, Matrix.mul_apply, Matrix.toBlocks₂₂, submatrix, delayedLoop]

example : observed delayedLoop () () = 1 ∧
    observed delayedLoop () () = delayedLoop (.inl ()) (.inl ()) + 1 / 2 ∧
    ∑' n, ∑ w, exitWord delayedLoop () n false w = 1 := by
  obtain ⟨-, -, hex⟩ := excursions delayedLoop delayedLoop_rows delayedLoop_esc
  obtain ⟨-, -, hst⟩ := stochastic delayedLoop delayedLoop_rows delayedLoop_esc
  have one : observed delayedLoop () () = 1 := by
    simpa using sum_row_of_mem_rowStochastic hst ()
  have e := hex () ()
  simp only [Fintype.sum_bool] at e
  norm_num [delayedLoop] at e
  refine ⟨one, ?_, ?_⟩
  · norm_num [delayedLoop]; linarith
  · linarith
