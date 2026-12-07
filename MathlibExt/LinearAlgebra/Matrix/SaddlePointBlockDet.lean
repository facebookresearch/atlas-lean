/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Nonsingularity of saddle-point block matrices

The saddle-point (KKT) matrix `[[0, A], [Aᵀ, W]]` over the reals, with `W` positive definite and
the real transpose `Aᵀ` injective, is nonsingular. (A complex version would need the conjugate
transpose.)

## Main declarations

* `Matrix.det_fromBlocks_zero_transpose_ne_zero_of_posDef`
-/

@[expose] public section

open Matrix

namespace Matrix

/-- For real matrices, if the real transpose satisfies `Aᵀ s = 0 → s = 0` and `W` is positive
definite, then `det [[0, A], [Aᵀ, W]] ≠ 0`. -/
theorem det_fromBlocks_zero_transpose_ne_zero_of_posDef {n p : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ s : Fin p → ℝ, A.transpose.mulVec s = 0 → s = 0)
    (hW : W.PosDef) :
    (fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A A.transpose W).det ≠ 0 := by
  set B := fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) A A.transpose W
  have hinj : Function.Injective B.mulVec := by
    intro v w hvw
    have h0 : B.mulVec (v - w) = 0 := by
      simp [Matrix.mulVec_sub, hvw]
    suffices hsuff : v - w = 0 by rwa [sub_eq_zero] at hsuff
    set u := v - w
    let s : Fin p → ℝ := u ∘ Sum.inl
    let t : Fin n → ℝ := u ∘ Sum.inr
    have hBu : B.mulVec u = Sum.elim
      ((0 : Matrix (Fin p) (Fin p) ℝ).mulVec s + A.mulVec t)
      (A.transpose.mulVec s + W.mulVec t) := by
      exact fromBlocks_mulVec _ _ _ _ u
    rw [h0] at hBu
    have htop : A.mulVec t = 0 := by
      have h := congr_fun hBu.symm
      funext i
      have hi := h (Sum.inl i)
      simpa [Sum.elim_inl, zero_mulVec, zero_add] using hi
    have hbot : A.transpose.mulVec s + W.mulVec t = 0 := by
      have h := congr_fun hBu.symm
      funext j
      have hj := h (Sum.inr j)
      simpa [Sum.elim_inr] using hj
    have hdot_eq : dotProduct t (A.transpose.mulVec s) = dotProduct (A.mulVec t) s := by
      simp [dotProduct_mulVec, vecMul_transpose]
    have hdot_zero : dotProduct t (A.transpose.mulVec s) = 0 := by
      rw [hdot_eq, htop, zero_dotProduct]
    have hWt : dotProduct t (W.mulVec t) = 0 := by
      have hadd := congr_arg (dotProduct t) hbot
      simp [dotProduct_add, hdot_zero] at hadd
      linarith
    have ht0 : t = 0 := by
      by_contra ht
      have hpos := hW.dotProduct_mulVec_pos (x := t) ht
      simp only [star_trivial] at hpos
      linarith
    have hAts0 : A.transpose.mulVec s = 0 := by
      have := hbot
      rw [ht0, mulVec_zero, add_zero] at this
      exact this
    have hs0 : s = 0 := hA s hAts0
    funext x
    rcases x with i | j
    · exact congr_fun hs0 i
    · exact congr_fun ht0 j
  have hunit : IsUnit B := mulVec_injective_iff_isUnit.mp hinj
  exact ((isUnit_iff_isUnit_det B).mp hunit).ne_zero

end Matrix
