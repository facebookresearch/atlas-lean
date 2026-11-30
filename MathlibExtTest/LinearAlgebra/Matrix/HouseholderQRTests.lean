/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HouseholderQR
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Submodule WithLp MathlibExt.LinearAlgebra.Matrix.QR

namespace MathlibExtTest.LinearAlgebra.Matrix.HouseholderQR

local notation "e₁" => (Pi.single 0 1 : Fin 2 → ℝ)
local notation "x" => (![7, 24] : Fin 2 → ℝ)
local notation "H(" u ")" => (1 - (2 : ℝ) • vecMulVec u u)

private lemma norm_pair (a b r : ℝ) (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖toLp 2 (![a, b] : Fin 2 → ℝ)‖ = r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hr, Fin.sum_univ_two]
  simpa [Real.norm_eq_abs, sq_abs] using hsq

-- The normal (3/5, 4/5) gives a matrix with nonzero off-diagonal entries. Check all
-- four entries and verify symmetry and orthogonality by explicit matrix arithmetic.
example :
    let u : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let H : Matrix (Fin 2) (Fin 2) ℝ := H(u)
    H = !![7 / 25, -24 / 25; -24 / 25, -7 / 25] ∧ Hᵀ = H ∧ H * Hᵀ = 1 := by
  intro u H
  have hH : H = !![7 / 25, -24 / 25; -24 / 25, -7 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, u, Matrix.one_apply, vecMulVec_apply]
  refine ⟨hH, ?_, ?_⟩
  · rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Matrix.one_apply]

-- For the vertical normal, independently probe both the fixed horizontal direction and
-- the negated vertical direction, for the matrix and for the geometric reflection.
example :
    let u : Fin 2 → ℝ := ![0, 1]
    let K := (ℝ ∙ toLp 2 u)ᗮ
    H(u) *ᵥ e₁ = e₁ ∧ H(u) *ᵥ u = -u ∧
      K.reflection (toLp 2 e₁) = toLp 2 e₁ ∧
      K.reflection (toLp 2 u) = -toLp 2 u := by
  intro u K
  refine ⟨?_, ?_, ?_, Submodule.reflection_orthogonalComplement_singleton_eq_neg _⟩
  · simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    ext i
    fin_cases i <;> norm_num [u, dotProduct, Fin.sum_univ_two, Pi.single_apply, Pi.smul_apply]
  · ext i
    fin_cases i <;> norm_num [u, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      dotProduct, Fin.sum_univ_two]
  · apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_toLp_toLp]
    norm_num [u, dotProduct, Fin.sum_univ_two, Pi.single_apply]

-- Both choices work for (7,24). The two differences have lengths 40 and 30,
-- respectively, so the normal and the reflected vector can both be checked exactly.
example :
    let y := x - (-25 : ℝ) • e₁
    let u := ‖toLp 2 y‖⁻¹ • y
    u = ![4 / 5, 3 / 5] ∧ ‖toLp 2 u‖ = 1 ∧ H(u) *ᵥ x = ![-25, 0] := by
  intro y u
  have hy : y = ![32, 24] := by
    ext i
    change x i - (-25 : ℝ) * e₁ i = _
    fin_cases i <;> norm_num [Pi.single_apply]
  have hlen : ‖toLp 2 y‖ = 40 := by rw [hy]; exact norm_pair _ _ _ (by norm_num) (by norm_num)
  have hu : u = ![4 / 5, 3 / 5] := by
    change ‖toLp 2 y‖⁻¹ • y = _
    rw [hlen, hy]
    ext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul]
  refine ⟨hu, ?_, ?_⟩
  · rw [hu]; exact norm_pair _ _ _ (by norm_num) (by norm_num)
  · rw [hu]
    ext i
    fin_cases i <;> norm_num [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
      dotProduct, Fin.sum_univ_two]

example :
    let y := x - (25 : ℝ) • e₁
    let u := ‖toLp 2 y‖⁻¹ • y
    u = ![-3 / 5, 4 / 5] ∧ H(u) *ᵥ x = ![25, 0] := by
  intro y u
  have hy : y = ![-18, 24] := by
    ext i
    change x i - (25 : ℝ) * e₁ i = _
    fin_cases i <;> norm_num [Pi.single_apply]
  have hlen : ‖toLp 2 y‖ = 30 := by rw [hy]; exact norm_pair _ _ _ (by norm_num) (by norm_num)
  have hu : u = ![-3 / 5, 4 / 5] := by
    change ‖toLp 2 y‖⁻¹ • y = _
    rw [hlen, hy]
    ext i
    fin_cases i <;> norm_num [Pi.smul_apply, smul_eq_mul]
  refine ⟨hu, ?_⟩
  rw [hu]
  ext i
  fin_cases i <;> norm_num [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    dotProduct, Fin.sum_univ_two]

-- A zero first coordinate still uses sign +1, not 0. The target is -e₁,
-- and the trailing coordinate survives forming the difference.
example :
    let v : Fin 2 → ℝ := ![0, 1]
    let s : ℝ := if v 0 < 0 then -1 else 1
    let c := -s * ‖toLp 2 v‖
    let y := v - c • e₁
    c = -1 ∧ y = ![1, 1] ∧ |y 0| = 1 := by
  intro v s c y
  have hv : ‖toLp 2 v‖ = 1 := norm_pair _ _ _ (by norm_num) (by norm_num)
  have hc : c = -1 := by norm_num [c, s, v, hv]
  have hy : y = ![1, 1] := by
    ext i
    change v i - c * e₁ i = _
    fin_cases i <;> norm_num [hc, v, Pi.single_apply]
  exact ⟨hc, hy, by rw [hy]; norm_num⟩

-- In dimension one, the same-sign target of -2 is the input itself, so its
-- difference is zero. The opposite-sign target is +2 and negates the input.
example :
    let v : Fin 1 → ℝ := Pi.single 0 (-2)
    let e : Fin 1 → ℝ := Pi.single 0 1
    let s : ℝ := if v 0 < 0 then -1 else 1
    let c := -s * ‖toLp 2 v‖
    let y := v - c • e
    let u := ‖toLp 2 y‖⁻¹ • y
    v - (-2 : ℝ) • e = 0 ∧ c = 2 ∧ y 0 = -4 ∧ |y 0| = 4 ∧ H(u) *ᵥ v = c • e := by
  intro v e s c y u
  have hv : ‖toLp 2 v‖ = 2 := by simp [v, PiLp.toLp_single, PiLp.norm_single]
  have hc : c = 2 := by norm_num [c, s, v, hv]
  have hy : y = Pi.single 0 (-4) := by
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    norm_num [y, hc, v, e]
  have hlen : ‖toLp 2 y‖ = 4 := by
    rw [hy, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  have hu : u = Pi.single 0 (-1) := by
    change ‖toLp 2 y‖⁻¹ • y = _
    rw [hlen, hy]
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    norm_num [Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, hc, by simp [hy], by rw [hy]; norm_num, ?_⟩
  · ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    norm_num [v, e]
  · rw [hu]
    ext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    norm_num [v, e, hc, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_apply,
      dotProduct, Fin.sum_univ_one]

-- Client of the public theorem: select the opposite-sign scalar and use the
-- admissibility facts to invoke the mapping conclusion, without opening a definition.
example :
    let y := x - (-25 : ℝ) • e₁
    let u := ‖toLp 2 y‖⁻¹ • y
    H(u) *ᵥ x = (-25 : ℝ) • e₁ := by
  have hx : x ≠ 0 := by
    intro hz
    have h := congrFun hz (0 : Fin 2)
    norm_num at h
  have hlen : ‖toLp 2 x‖ = 25 := norm_pair _ _ _ (by norm_num) (by norm_num)
  obtain ⟨hmap, hsign⟩ := (householder_reflection_maps_to_first 1).2 x hx
  have hc : -(if x 0 < 0 then (-1 : ℝ) else 1) * ‖toLp 2 x‖ = -25 := by norm_num [hlen]
  have hne : x ≠ (-25 : ℝ) • e₁ := hc ▸ hsign.2.1
  exact (hmap (-25) (Or.inr (congrArg Neg.neg hlen.symm)) hne).2

end MathlibExtTest.LinearAlgebra.Matrix.HouseholderQR
