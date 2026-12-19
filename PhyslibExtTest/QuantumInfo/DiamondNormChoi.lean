/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.DiamondNormChoi

noncomputable section
open Matrix PhyslibExt.QuantumInfo.DiamondNormChoi
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace PhyslibExtTest.QuantumInfo.DiamondNormChoi

/-- The map that retains just the upper off-diagonal matrix entry. This is not a positive map. -/
private def strip : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun W := single 0 1 (W 0 1)
  map_add' U V := by ext i j; simp [Matrix.single]; split_ifs <;> simp
  map_smul' z W := by ext i j; simp [Matrix.single]

/-- Projectors onto the two sectors of the amplified space. -/
private abbrev sector (k : ℕ) (b : Fin 2) : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ :=
  diagonal fun p ↦ if p.1 = b then 1 else 0
private lemma sector_contract (k : ℕ) (b : Fin 2) : ‖sector k b‖ ≤ 1 := by
  let P := sector k b
  have sq : Pᴴ * P = P := by
    rw [show P = diagonal (fun p : Fin 2 × Fin k ↦ if p.1 = b then (1 : ℂ) else 0) from rfl,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; ext p; by_cases e : p.1 = b <;> simp [e]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P; rw [sq] at h
  change ‖P‖ ≤ 1; nlinarith [sq_nonneg (‖P‖ - 1)]
private lemma strip_amplified {k : ℕ} (W : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    (strip.kron (MatrixMap.id (Fin k) ℂ)) W = sector k 0 * W * sector k 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [MatrixMap.kron_def]; fin_cases i <;> fin_cases j <;>
    simp [strip, MatrixMap.id, Matrix.single, sector, Matrix.mul_apply,
      diagonal_apply, ite_and]
private lemma norm_single {K : Type*} [Fintype K] [DecidableEq K] (i j : K) :
    (single i j (1 : ℂ)).traceNorm = 1 := by
  let M := single i j (1 : ℂ); let P := single j j (1 : ℂ)
  have eq : Mᴴ * M = P := by
    ext a b; by_cases h : j = a <;> by_cases e : j = b <;>
      simp [M, P, Matrix.single, Matrix.mul_apply, ite_and, h, e]
  have sq : P * P = P := by
    ext a b; by_cases h : j = a <;> by_cases e : j = b <;>
      simp [P, Matrix.single, Matrix.mul_apply, ite_and, h, e]
  have ps : P.PosSemidef := eq ▸ posSemidef_conjTranspose_mul_self M
  change M.traceNorm = 1; rw [traceNorm, eq, CFC.sqrt_unique sq ps.nonneg]
  simp [P, Matrix.trace, Matrix.single]

-- Rank-one input |0⟩⟨1|, not a state, saturates the amplification bound already for k = 1.
-- The Choi maximum reaches the same value even though the map is not Hermiticity preserving.
example : IsGreatest (amplifiedValues strip) 1 ∧ IsGreatest (choiValues strip) 1 := by
  obtain ⟨t, ha, hc, _⟩ := exists_common_maximum strip
  let W := single ((0, 0) : Fin 2 × Fin 1) ((1, 0) : Fin 2 × Fin 1) (1 : ℂ)
  have fixed : (strip.kron (MatrixMap.id (Fin 1) ℂ)) W = W := by
    rw [strip_amplified]; ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;>
      fin_cases b <;> simp [W, sector, Matrix.single, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, diagonal_apply]
  have lo := ha.2 (show 1 ∈ amplifiedValues strip from
    ⟨1, by decide, W, (norm_single _ _).le, by rw [fixed, norm_single]⟩)
  obtain ⟨k, _, Z, hZ, ht⟩ := ha.1
  have hi : t ≤ 1 := by
    rw [ht, strip_amplified]
    exact (traceNorm_sandwich_le (sector_contract k 0) (sector_contract k 1)).trans hZ
  simpa only [le_antisymm hi lo] using And.intro ha hc

-- The Choi matrix is |00⟩⟨11| in output–input order. The two off-diagonal matrix units
-- directly witness the failure to preserve adjoints.
example : strip.choi_matrix = single (0, 0) (1, 1) 1 ∧
    strip (single 0 1 1) ≠ (strip (single 1 0 1))ᴴ := by
  constructor
  · ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [MatrixMap.choi_matrix, strip, Matrix.single]
  · intro e; have h := congrFun₂ e 0 1; norm_num [strip, Matrix.single, conjTranspose_apply] at h

/-- Ordinary transpose, with no complex conjugation. -/
private def trans : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun W := Wᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Transposing one qubit of the Bell projector gives one half of SWAP, whose trace norm is two.
-- This exercises a reference of dimension two rather than only the unamplified map.
example : (2 : ℝ) ∈ amplifiedValues trans := by
  let B := Fin 2 × Fin 2
  let ρ := MState.pure (Ket.MES (Fin 2))
  let S : Matrix B B ℂ := of fun a b ↦ if a = b.swap then 1 else 0
  have ent (a b c d : Fin 2) : ρ.m (a, b) (c, d) = if a = b ∧ c = d then 1 / 2 else 0 := by
    rw [show ρ = MState.pure (Ket.MES (Fin 2)) from rfl, MState.pure_apply]
    simp only [Ket.MES, Ket.apply]; split_ifs <;>
      simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]
  have sq : Sᴴ * S = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
        B]
  have tn : S.traceNorm = 4 := by
    rw [Matrix.traceNorm, sq]; norm_num [B]
  have out : (trans.kron (MatrixMap.id (Fin 2) ℂ)) ρ.m = (1 / 2 : ℂ) • S := by
    have t (M : Matrix (Fin 2) (Fin 2) ℂ) (i j) : trans M i j = M j i := rfl
    ext ⟨a, b⟩ ⟨c, d⟩; rw [MatrixMap.kron_def]; simp only [ent, t]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [MatrixMap.id, Matrix.single, Fin.sum_univ_two, S, B]
  refine ⟨2, by decide, ρ.m, ρ.traceNorm_eq_one.le, ?_⟩
  rw [out, Matrix.traceNorm_smul, tn]; norm_num

end PhyslibExtTest.QuantumInfo.DiamondNormChoi
