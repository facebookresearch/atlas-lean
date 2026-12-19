/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricAbsoluteOffsetLoss
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w z : I → ℝ) (hw : ∀ i, 0 < w i) (e : Equiv.Perm I)
    (we : ∀ i, w (e i) = w i) (ze : ∀ i, z (e i) = -z i) (b : ℝ) (i : I)
    (gap : |z i| < |b|) : (∑ i, w i * |z i|) < ∑ i, w i * |b + z i| := by
  have t := symmetric_absolute_offset_loss w z hw e we ze b
  have le := sub_nonneg.mp t.2.2.1
  have ne : (∑ i, w i * |b + z i|) ≠ ∑ i, w i * |0 + z i| :=
    fun h => gap.not_ge (t.2.2.2.1.mp h i)
  simpa using lt_of_le_of_ne le ne.symm

namespace MathlibExtTest.SymmetricAbsoluteOffsetLoss

/-! Scores `(-2,-1,1,2)` with weights `(3,2,2,3)`, paired by reversal. The weights sum to `10`,
not one: the weighted loss goes from `16` at offsets `0` and `±1` to `20` at `±2`. -/

private noncomputable def w : Fin 4 → ℝ := ![3, 2, 2, 3]
private noncomputable def z : Fin 4 → ℝ := ![-2, -1, 1, 2]

private theorem hw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
private theorem we : ∀ i, w (Fin.revPerm i) = w i := by
  intro i; fin_cases i <;> simp [w, Fin.rev]
private theorem ze : ∀ i, z (Fin.revPerm i) = -z i := by
  intro i; fin_cases i <;> norm_num [z, Fin.rev]

example : (∑ i, w i * |0 + z i|) = 16 ∧ (∑ i, w i * |1 + z i|) = 16 ∧
    (∑ i, w i * |-1 + z i|) = 16 ∧ (∑ i, w i * |2 + z i|) = 20 ∧
    (∑ i, w i * |-2 + z i|) = 20 ∧ (∑ i, w i * (2 + z i) ^ 2) = 68 ∧
    (∑ i, w i * (-2 + z i) ^ 2) = 68 := by
  norm_num [Fin.sum_univ_four, w, z, abs_of_nonneg, abs_of_nonpos]

/-- The theorem's excess formula at offset `2`: the weighted loss rises by `4`. -/
example : (∑ i, w i * |2 + z i|) - (∑ i, w i * |0 + z i|) = 4 := by
  rw [(symmetric_absolute_offset_loss w z hw Fin.revPerm we ze 2).2.1]
  norm_num [Fin.sum_univ_four, w, z]

/-- The theorem's equality criterion: offset `1` minimizes, offset `2` does not. -/
example : (∑ i, w i * |1 + z i|) = ∑ i, w i * |0 + z i| ∧
    (∑ i, w i * |2 + z i|) ≠ ∑ i, w i * |0 + z i| := by
  refine ⟨(symmetric_absolute_offset_loss w z hw Fin.revPerm we ze 1).2.2.2.1.mpr ?_, fun h => ?_⟩
  · intro i; fin_cases i <;> norm_num [z]
  · have := (symmetric_absolute_offset_loss w z hw Fin.revPerm we ze 2).2.2.2.1.mp h 1
    norm_num [z] at this

/-- A single positive-weight zero score: only offset `0` minimizes. -/
example (b : ℝ) :
    (∑ _i : Unit, (1 : ℝ) * |b + 0|) = ∑ _i : Unit, (1 : ℝ) * |0 + 0| ↔ b = 0 := by
  rw [(symmetric_absolute_offset_loss (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
    (fun _ => one_pos) (Equiv.refl _) (fun _ => rfl) (fun _ => by simp) b).2.2.2.1]
  simp

/-- An empty index: every offset minimizes, the sums being zero. -/
example (b : ℝ) : (∑ i : Empty, (fun _ => (1 : ℝ)) i * |b + (fun _ => (0 : ℝ)) i|) =
    ∑ i : Empty, (fun _ => (1 : ℝ)) i * |0 + (fun _ => (0 : ℝ)) i| :=
  (symmetric_absolute_offset_loss (fun _ : Empty => (1 : ℝ)) (fun _ => 0)
    (fun _ => one_pos) (Equiv.refl _) (fun _ => rfl) (fun i => i.elim) b).2.2.2.1.mpr
    (fun i => i.elim)

end MathlibExtTest.SymmetricAbsoluteOffsetLoss
