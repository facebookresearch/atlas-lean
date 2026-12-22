/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TridiagonalHadamardPower
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Fractional powers above and below the tridiagonal threshold

At exponent $3/2$ we use the two preservation clauses on different inputs, including a
singular one with zero diagonal. At exponent $1/2$ an independently certified positive
definite matrix gives a strictly negative quadratic value after taking the entrywise root.
-/

namespace Matrix.TridiagonalPower.Examples
private abbrev F := Fin 3
private abbrev M := Matrix F F ℝ
private def allowed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0
private noncomputable def U : M := !![1, 1, 0; 1, 9 / 4, 1; 0, 1, 1]
private noncomputable def L : M := !![1, 1, 0; 0, 1 / 2, 0; 0, 1, 1]
private lemma pd : U.PosDef := by
  have he : U = Lᴴ * L := by
    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_succ, conjTranspose_apply, U, L]
  rw [he]; exact PosDef.conjTranspose_mul_self L
    (mulVec_injective_of_det_ne_zero (by norm_num [L, det_fin_three]))
private lemma admissible : allowed U := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> norm_num [U]
example : (U.map (fun b ↦ b ^ (3 / 2 : ℝ))).PosDef :=
  (preserves_posSemidef_posDef_iff (n := 3) le_rfl (by norm_num : 0 < (3 / 2 : ℝ))).2.mpr
    (by norm_num) U admissible pd

private def v : Fin 4 → ℝ := ![1, 4, 0, 0]
private def S := vecMulVec v v
private lemma singular_psd : S.PosSemidef := by simpa [S] using posSemidef_vecMulVec_self_star v
private lemma sparse : allowed S := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> norm_num [S, vecMulVec, v]
example : (S.map (fun b ↦ b ^ (3 / 2 : ℝ))).PosSemidef ∧ S 2 2 = 0 ∧
    S 0 1 ^ (3 / 2 : ℝ) = 8 := by
  refine ⟨(preserves_posSemidef_posDef_iff (n := 4) (by norm_num) (by norm_num : 0 < (3 / 2 : ℝ)))
    |>.1.mpr (by norm_num) S sparse singular_psd, by norm_num [S, vecMulVec, v], ?_⟩
  change (1 * 4 : ℝ) ^ (3 / 2 : ℝ) = 8
  rw [one_mul, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num),
    ← Real.sqrt_eq_rpow]; norm_num

private noncomputable def root := U.map (fun b ↦ b ^ (1 / 2 : ℝ))
private def z : F → ℝ := ![1, -1, 1]
private lemma negative_value : z ⬝ᵥ root *ᵥ z = -(1 / 2 : ℝ) := by
  have e : Real.sqrt (9 / 4) = 3 / 2 := by rw [Real.sqrt_div (by norm_num)]; norm_num
  norm_num [root, U, z, mulVec, dotProduct, Fin.sum_univ_succ, ← Real.sqrt_eq_rpow, e]
private lemma not_psd : ¬root.PosSemidef := by
  intro h; have e := h.dotProduct_mulVec_nonneg z
  simp only [star_trivial, negative_value] at e; norm_num at e

-- Necessity applies at the fixed larger order, not just over a union of all orders.
example : ¬∀ A : Matrix (Fin 5) (Fin 5) ℝ, allowed A → A.PosDef →
    (A.map (fun b ↦ b ^ (1 / 2 : ℝ))).PosDef := by
  intro h
  have bad := (preserves_posSemidef_posDef_iff (n := 5) (by norm_num)
    (by norm_num : 0 < (1 / 2 : ℝ))).2.mp h
  norm_num at bad

end Matrix.TridiagonalPower.Examples
