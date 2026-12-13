/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FrameErasureCompensatingDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reconstruction and loss of spanning under erasure

Two erased rows give a nondiagonal correction system. In contrast, erasing one row of
an orthonormal basis destroys injectivity and no reconstruction from the survivor exists.
-/

namespace Matrix.FrameErasure.Examples

private abbrev One := Fin 1
private abbrev Two := Fin 2
private def er : Matrix Two One ℂ := !![1; Complex.I]
private def keep : Matrix Two One ℂ := !![1; 2]
private noncomputable def G := erᴴ * er + keepᴴ * keep
private noncomputable def Y := G⁻¹ * erᴴ
private noncomputable def V := G⁻¹ * keepᴴ
private noncomputable def H := 1 - er * Y
private noncomputable def corrected := V + Y * H⁻¹ * er * V

private lemma full : Function.Injective (fromRows er keep).mulVec := by
  intro x y eq; funext i; fin_cases i
  have h := congrFun eq (Sum.inr (0 : Two))
  simpa [fromRows_mulVec, keep, mulVec, dotProduct] using h

private lemma numeric : corrected = !![1 / 5, 2 / 5] := by
  have g : G⁻¹ = !![1 / 7] := by
    apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
    norm_num [G, er, keep, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      map_ofNat, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  have e : Y = !![1 / 7, -Complex.I / 7] := by
    rw [Y, g]; ext i j; fin_cases i; fin_cases j <;> norm_num [er, Matrix.mul_apply,
      conjTranspose_apply]; ring
  have c : V = !![1 / 7, 2 / 7] := by
    rw [V, g]; ext i j; fin_cases i; fin_cases j <;> norm_num [keep, Matrix.mul_apply,
      conjTranspose_apply]
  have h : H = !![6 / 7, Complex.I / 7; -Complex.I / 7, 6 / 7] := by
    rw [H, e]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [er, Matrix.mul_apply,
      Matrix.one_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  have inv : H⁻¹ = !![6 / 5, -Complex.I / 5; Complex.I / 5, 6 / 5] := by
    apply inv_eq_right_inv; rw [h]; ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]
  rw [corrected, inv, c, e]; ext i j; fin_cases i; fin_cases j <;>
    norm_num [er, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

example : IsUnit H ∧ corrected = !![1 / 5, 2 / 5] ∧ corrected * keep = 1 ∧
    corrected *ᵥ ![5 + 5 * Complex.I, 10 + 10 * Complex.I] = ![5 + 5 * Complex.I] := by
  have hi : Function.Injective keep.mulVec := by
    intro x y eq; funext i; fin_cases i
    have h := congrFun eq 0; simpa [keep, mulVec, dotProduct] using h
  have thm := survives_iff_and_compensating_dual er keep full
  have good := thm.1.mp hi
  refine ⟨good, numeric, (thm.2.2 good).2.2.1, ?_⟩
  rw [numeric]; funext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]; ring

private def lost : Matrix One Two ℂ := !![0, 1]
private def remaining : Matrix One Two ℂ := !![1, 0]
private lemma basis_full : Function.Injective (fromRows lost remaining).mulVec := by
  intro x y eq
  have h := congrFun eq (Sum.inl (0 : One)); have k := congrFun eq (Sum.inr (0 : One))
  simp [lost, remaining, mulVec, dotProduct, Fin.sum_univ_two] at h k
  funext i; fin_cases i <;> assumption
private lemma not_injective : ¬Function.Injective remaining.mulVec := by
  intro h
  have e := h (a₁ := (![0, 1] : Two → ℂ)) (a₂ := 0) (by
    funext i; fin_cases i; norm_num [remaining, mulVec, dotProduct, Fin.sum_univ_two])
  have v := congrFun e 1; norm_num at v
private lemma no_reconstruction : ¬∃ L : Matrix Two One ℂ, L * remaining = 1 :=
  fun h ↦ not_injective ((survives_iff_and_compensating_dual lost remaining basis_full).2.1.mpr h)
example : ¬IsUnit (1 - lost * ((lostᴴ * lost + remainingᴴ * remaining)⁻¹ * lostᴴ)) ∧
    ¬∃ L : Matrix Two One ℂ, L * remaining = 1 :=
  ⟨fun h ↦ not_injective ((survives_iff_and_compensating_dual lost remaining basis_full).1.mpr h),
    no_reconstruction⟩

end Matrix.FrameErasure.Examples
