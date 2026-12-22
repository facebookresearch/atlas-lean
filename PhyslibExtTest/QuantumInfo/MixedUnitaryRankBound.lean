/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.MixedUnitaryRankBound
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix PhyslibExt.QuantumInfo.Channels
open scoped Matrix ComplexOrder

namespace PhyslibExtTest.QuantumInfo.MixedUnitaryRankBound

private abbrev Q := Fin 2
private abbrev M := Matrix Q Q ℂ
private def pauli : Fin 3 → M := ![1, !![0, 1; 1, 0], !![1, 0; 0, -1]]

private def U (i : Fin 3) : unitaryGroup Q ℂ := ⟨pauli i, by
  apply mem_unitaryGroup_iff'.mpr; ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, conjTranspose_apply]⟩

private noncomputable def t : ℂ := (↑(Real.sqrt (1 / 3)) : ℂ)
private lemma ts : t * star t = (1 / 3 : ℂ) := by
  dsimp only [t]; rw [show star (↑(Real.sqrt (1 / 3)) : ℂ) = _ from Complex.conj_ofReal _]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
private lemma tn : t ≠ 0 := by
  dsimp only [t]; exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).ne'
private noncomputable def K (i : Fin 3) : M := t • (U i).val
private lemma scaled (i j) : (K i)ᴴ * K j = (1 / 3 : ℂ) • ((pauli i)ᴴ * pauli j) := by
  simp only [K, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ts]; rfl

private lemma complete : ∑ i, (K i)ᴴ * K i = 1 := by
  have id (i) : (pauli i)ᴴ * pauli i = 1 := mem_unitaryGroup_iff'.mp (U i).2
  simp only [scaled, id, Fin.sum_univ_three]; ext i j
  by_cases h : i = j <;> norm_num [Matrix.one_apply, h]

private noncomputable abbrev Φ := ofKraus K complete
private lemma independent : LinearIndependent ℂ K := by
  apply Fintype.linearIndependent_iff.mpr; intro c h j
  have point (i j : Q) := congrFun (congrFun h i) j
  have a := point 0 0; have b := point 1 1; have x := point 0 1
  simp [Fin.sum_univ_three, K, U, pauli, Matrix.smul_apply] at a b x
  fin_cases j
  · change c 0 = 0
    exact (mul_eq_zero.mp (show c 0 * t = 0 by linear_combination (a + b) / 2)).resolve_right tn
  · change c 1 = 0; exact x.resolve_right tn
  · change c 2 = 0
    exact (mul_eq_zero.mp (show c 2 * t = 0 by linear_combination (a - b) / 2)).resolve_right tn

private lemma rep_three : ∑ i, (1 / 3 : ℝ) • (CPTPMap.ofUnitary (U i)).map = Φ.map := by
  ext X : 1; rw [ofKraus_map, MatrixMap.of_kraus]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  change (1 / 3 : ℝ) • ((U i).val * X * (U i).valᴴ) = K i * X * (K i)ᴴ
  rw [K, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (star t), ts]; ext a b; simp [Matrix.smul_apply, Complex.real_smul]

private lemma mixed : IsMixedUnitary Φ :=
  ⟨3, fun _ ↦ 1 / 3, U, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three], rep_three⟩

-- Three Kraus directions, but four independent products: the refined bound is six, rather than
-- the dimension-blind r²+1 = 10 or the general r²−r+1 = 7.
private lemma four_products : 4 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range
    (fun ij : Fin 3 × Fin 3 ↦ (K ij.1)ᴴ * K ij.2))) := by
  let P (ij : Fin 3 × Fin 3) := (K ij.1)ᴴ * K ij.2
  let pairs : Fin 4 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 2)]
  have li : LinearIndependent ℂ (P ∘ pairs) := by
    apply Fintype.linearIndependent_iff.mpr; intro c h j
    have point (a b : Q) := congrFun (congrFun h a) b
    have a := point 0 0; have b := point 1 1; have x := point 0 1; have y := point 1 0
    norm_num [Fin.sum_univ_succ, P, pairs, scaled, pauli, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, conjTranspose_apply] at a b x y
    fin_cases j
    · change c 0 = 0; linear_combination 3 * (a + b) / 2
    · change c 1 = 0; linear_combination 3 * (x + y) / 2
    · change c 2 = 0; linear_combination 3 * (a - b) / 2
    · change c 3 = 0; linear_combination 3 * (y - x) / 2
  have le :=
    Submodule.finrank_mono (Submodule.span_mono (R := ℂ) (Set.range_comp_subset_range pairs P))
  simpa [finrank_span_eq_card li] using le

private lemma rank_le : Φ.choi.rank ≤ 3 := by
  change (MatrixMap.of_kraus K K).choi_matrix.rank ≤ 3
  let V : Matrix (Q × Q) (Fin 3) ℂ := of fun p i ↦ K i p.1 p.2
  have gram : (MatrixMap.of_kraus K K).choi_matrix = V * Vᴴ := by
    rw [MatrixMap.choi_of_kraus]; ext a b
    simp [V, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
  rw [gram, rank_self_mul_conjTranspose]; exact V.rank_le_card_width

example : IsMixedUnitary Φ ∧ ∃ (N : ℕ) (p : Fin N → ℝ) (W : Fin N → unitaryGroup Q ℂ),
    N ≤ 6 ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • (CPTPMap.ofUnitary (W i)).map = Φ.map := by
  refine ⟨mixed, ?_⟩
  obtain ⟨N, p, W, b, hp, s, e⟩ :=
    mixed.exists_decomposition_of_choi_rank K (ofKraus_map ..) independent
  have le : Φ.choi.rank ^ 2 ≤ 9 := Nat.pow_le_pow_left rank_le 2
  exact ⟨N, p, W, by have := four_products; omega, hp, s, e⟩

-- Compress a deliberately redundant list of nine positive-weight conjugations. The returned
-- map into Fin 9 certifies that no new unitary has been inserted.
example : let W : Fin 9 → unitaryGroup Q ℂ := fun j ↦ U ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
    ∃ (N : ℕ) (p : Fin N → ℝ) (j : Fin N → Fin 9),
      N ≤ 6 ∧ Function.Injective j ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • (CPTPMap.ofUnitary (W (j i))).map = Φ.map := by
  intro W
  have rep : ∑ j, (1 / 9 : ℝ) • (CPTPMap.ofUnitary (W j)).map = Φ.map := by
    rw [← rep_three]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    let f (j : Fin 3) := (CPTPMap.ofUnitary (U j)).map
    change (1 / 9 : ℝ) • f 0 + ((1 / 9 : ℝ) • f 1 + ((1 / 9 : ℝ) • f 2 +
      ((1 / 9 : ℝ) • f 0 + ((1 / 9 : ℝ) • f 1 + ((1 / 9 : ℝ) • f 2 +
      ((1 / 9 : ℝ) • f 0 + ((1 / 9 : ℝ) • f 1 + (1 / 9 : ℝ) • f 2))))))) =
      (1 / 3 : ℝ) • f 0 + ((1 / 3 : ℝ) • f 1 + (1 / 3 : ℝ) • f 2)
    module
  obtain ⟨N, p, j, b, inj, hp, s, e⟩ :=
    exists_subdecomposition_of_choi_rank (fun _ : Fin 9 ↦ (1 / 9 : ℝ)) W
    (fun _ ↦ by norm_num) (by norm_num) rep K (ofKraus_map ..) independent
  have le : Φ.choi.rank ^ 2 ≤ 9 := Nat.pow_le_pow_left rank_le 2
  exact ⟨N, p, j, by have := four_products; omega, inj, hp, s, e⟩

end PhyslibExtTest.QuantumInfo.MixedUnitaryRankBound
