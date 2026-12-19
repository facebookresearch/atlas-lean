/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PPTDistillation

noncomputable section
open Matrix PhyslibExt.QuantumInfo.PPTDistillation
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.PPTDistillation

private abbrev Q := Fin 2
private abbrev D := Q × Q
private abbrev M := Matrix D D ℂ
private abbrev ρ := MState.pure (Ket.MES Q)
private abbrev g :=
  MatrixMap.kron (MatrixMap.id Q ℂ) (Matrix.transposeLinearEquiv Q Q ℂ ℂ).toLinearMap
private lemma entry (X : M) (a b c d : Q) : g X (a, b) (c, d) = X (a, d) (c, b) := by
  rw [MatrixMap.kron_def]; simp [MatrixMap.id, Matrix.single, Matrix.transposeLinearEquiv, ite_and]
private abbrev S : M := of fun i j ↦ if i = j.swap then 1 else 0
private abbrev r : M := (3 : ℝ)⁻¹ • 1
private lemma bell_entry (a b c d : Q) :
    ρ.m (a, b) (c, d) = if a = b ∧ c = d then 1 / 2 else 0 := by
  rw [MState.pure_apply]; simp only [Ket.MES, Ket.apply]; split_ifs <;>
    simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
private lemma swap_invol : Sᴴ = S ∧ S * S = 1 := by
  constructor <;> ext ⟨a, b⟩ ⟨c, d⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases d <;> norm_num [S, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq, D]
private lemma swap_pos : (1 + S).PosSemidef ∧ (1 - S).PosSemidef := by
  have h (L : M) (hL : Lᴴ = L) (h2 : L * L = 1) : (1 + L).PosSemidef := by
    have z := posSemidef_conjTranspose_mul_self (1 + L)
    have e : (1 / 2 : ℝ) • ((1 + L)ᴴ * (1 + L)) = 1 + L := by
      simp only [conjTranspose_add, conjTranspose_one, hL, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, h2]; ext i j; simp [Complex.real_smul]; ring
    rw [← e]; exact z.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))
  constructor
  · exact h _ swap_invol.1 swap_invol.2
  · have e := h (-S) (by rw [conjTranspose_neg, swap_invol.1])
      (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, swap_invol.2])
    simpa only [sub_eq_add_neg] using e
private lemma lower_effect : ∃ F : HermitianMat D ℂ, 0 ≤ F ∧ F ≤ 1 ∧ -r ≤ g F.mat ∧ g F.mat ≤ r ∧
    (ρ.m * F.mat).trace.re = 2 / 3 := by
  let F : HermitianMat D ℂ := (2 / 3 : ℝ) • ρ.M
  have h : g F.mat = (3 : ℝ)⁻¹ • S := by
    ext ⟨a, b⟩ ⟨c, d⟩; rw [entry]; change ((2 / 3 : ℝ) • ρ.m) (a, d) (c, b) = _
    simp only [Matrix.smul_apply, bell_entry]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [S, D, Complex.real_smul]
  have hp : 0 ≤ F := HermitianMat.zero_le_iff.mpr (ρ.psd.smul (by norm_num : 0 ≤ (2 / 3 : ℝ)))
  refine ⟨F, hp, ?_, ?_, ?_, ?_⟩
  · calc F ≤ (2 / 3 : ℝ) • (1 : HermitianMat D ℂ) :=
           smul_le_smul_of_nonneg_left ρ.le_one (by norm_num)
         _ ≤ 1 := by
           simpa using smul_le_smul_of_nonneg_right (show (2 / 3 : ℝ) ≤ 1 by norm_num)
             (zero_le_one : (0 : HermitianMat D ℂ) ≤ 1)
  · rw [h, ← sub_nonneg, sub_neg_eq_add, ← smul_add, add_comm]
    exact ((swap_pos.1).smul (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)).nonneg
  · rw [h, ← sub_nonneg, ← smul_sub]
    exact ((swap_pos.2).smul (show 0 ≤ (3 : ℝ)⁻¹ by norm_num)).nonneg
  · change (ρ.m * ((2 / 3 : ℝ) • ρ.m)).trace.re = _; rw [Matrix.mul_smul, MState.pure_mul_self,
      Matrix.trace_smul, show ρ.M.mat.trace = 1 from ρ.tr']; norm_num [Complex.real_smul]
private lemma upper_effect (F : HermitianMat D ℂ) (lo : -r ≤ g F.mat) (hi : g F.mat ≤ r) :
    (ρ.m * F.mat).trace.re ≤ 2 / 3 := by
  let X := g F.mat
  have pair : (S * X).trace.re = 2 * (ρ.m * F.mat).trace.re := by
    change (S * (g F.mat)).trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      entry, bell_entry, Fin.sum_univ_two]; norm_num [S, D, Complex.mul_re, Complex.mul_im]; ring
  have u := (RCLike.nonneg_iff.mp (swap_pos.1.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hi)))).1
  have l := (RCLike.nonneg_iff.mp (swap_pos.2.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr lo)))).1
  change 0 ≤ ((1 + S) * (r - X)).trace.re at u; change 0 ≤ ((1 - S) * (X- -r)).trace.re at l
  simp only [r, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Complex.add_re, Complex.sub_re] at l u
  norm_num [D, Complex.real_smul] at u l; linarith

-- A Bell pair distills a three-level pair with best overlap 2/3. The input is entangled and
-- the optimum lies at both signs of the partial-transpose constraint.
example : IsGreatest {v : ℝ | ∃ Λ : CPTPMap D (Fin 3 × Fin 3), IsCompletelyPPT Λ ∧
    v = ((Λ ρ).m * (MState.pure (Ket.MES (Fin 3))).m).trace.re} (2 / 3) := by
  obtain ⟨t, hc, he⟩ := exists_optimal_distillation 3 ρ
  obtain ⟨F, h₀, h₁, l, u, eq⟩ := lower_effect
  have lb := he.2 (show (2 / 3 : ℝ) ∈ _ from ⟨F, h₀, h₁, l, u, eq.symm⟩)
  obtain ⟨Y, _, _, lo, hi, y⟩ := he.1
  exact le_antisymm (y.le.trans (upper_effect Y lo hi)) lb ▸ hc

-- For target dimension one there is no orthogonal output complement to normalize.
example (σ : MState D) : IsGreatest {v : ℝ | ∃ Λ : CPTPMap D (Fin 1 × Fin 1), IsCompletelyPPT Λ ∧
    v = ((Λ σ).m * (MState.pure (Ket.MES (Fin 1))).m).trace.re} 1 := by
  obtain ⟨t, hc, _⟩ := exists_optimal_distillation 1 σ
  obtain ⟨Λ, _, ht⟩ := hc.1
  have eq : (MState.pure (Ket.MES (Fin 1))).m = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i; fin_cases j; fin_cases k; fin_cases l
    norm_num [MState.pure_apply, Ket.MES, Ket.apply]
  rw [eq, Matrix.mul_one, (Λ σ).tr'] at ht; change t = 1 at ht; exact ht ▸ hc

end PhyslibExtTest.QuantumInfo.PPTDistillation
