/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ZINBWaVE
public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nuclear-norm form of the ZINB-WaVE factor penalty

`WantedExt.Biology.ZINBWaVENuclearNormWanted.factorPenalty` and
`WantedExt.Biology.ZINBWaVENuclearNormWanted.balancedFactorPenalty` use the existing
squared Frobenius sums.

## Main results

`WantedExt.Biology.ZINBWaVENuclearNormWanted.nuclear_norm_factor_penalty` states the
trace identity, attained weighted and balanced minima, and explicit thin-SVD minimizers.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq
data", Nature Communications 9 (2018), 284, Methods, Lemma 1 and Corollary 1,
https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.ZINBWaVENuclearNormWanted

open Domains.Biology.Omics.ZINBWaVE (rowsSq)
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery (nuclearNorm)
open scoped Matrix MatrixOrder

/-- For real weights `s` and `t`, the factor penalty of real matrices `S` (`n × K`) and `T`
(`K × J`) is `(s ‖S‖_F² + t ‖T‖_F²) / 2`, where `‖·‖_F²` is the sum of squared entries
(`rowsSq _ none`). -/
def factorPenalty {n J K : ℕ} (s t : ℝ)
    (S : Matrix (Fin n) (Fin K) ℝ) (T : Matrix (Fin K) (Fin J) ℝ) : ℝ :=
  (s * rowsSq S none + t * rowsSq T none) / 2

/-- For a real scale `ε`, the balanced factor penalty of real matrices `W` (`n × K`) and `α`
(`K × J`) is `ε / 2 * (‖W‖_F² / n + ‖α‖_F² / J)`, where `n` and `J` are the numbers of cells and
genes and `‖·‖_F²` is the sum of squared entries (`rowsSq _ none`): the factor penalty with weight
`ε / n` on `W` and `ε / J` on `α`. -/
def balancedFactorPenalty {n J K : ℕ} (ε : ℝ)
    (W : Matrix (Fin n) (Fin K) ℝ) (α : Matrix (Fin K) (Fin J) ℝ) : ℝ :=
  ε / 2 * (rowsSq W none / (n : ℝ) + rowsSq α none / (J : ℝ))

private theorem nuclear_sum (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    nuclearNorm R = ∑ i : Fin J,
      (Matrix.toEuclideanLin R).singularValues i := by
  have hs : (Matrix.toEuclideanLin R).singularValues.support ⊆ Finset.range J := by
    rw [LinearMap.support_singularValues]
    apply Finset.range_mono
    exact (Matrix.toEuclideanLin R).finrank_range_le.trans_eq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := J))
  calc
    _ = ∑ i ∈ Finset.range J, (Matrix.toEuclideanLin R).singularValues i :=
      Finsupp.sum_of_support_subset _ hs (fun _ s => s) (by simp)
    _ = _ := (Fin.sum_univ_eq_sum_range _ J).symm
private theorem trace_sqrt (J : ℕ) (A : Matrix (Fin J) (Fin J) ℝ)
    (hA : A.PosSemidef) :
    Matrix.trace (CFC.sqrt A) = ∑ i, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA.nonneg, hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal, Function.comp_apply, Real.coe_sqrt, Real.coe_toNNReal']
  exact Finset.sum_congr rfl fun i _ => congrArg Real.sqrt
    (max_eq_left (hA.eigenvalues_nonneg i))
private theorem gram_map (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    Matrix.toEuclideanLin (Rᵀ * R) =
      (Matrix.toEuclideanLin R).adjoint ∘ₗ Matrix.toEuclideanLin R := by
  change Matrix.toLpLin 2 2 (Rᵀ * R) = _
  rw [Matrix.toLpLin_mul_same]
  change Matrix.toEuclideanLin Rᵀ ∘ₗ Matrix.toEuclideanLin R = _
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
private theorem nuclear_trace (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    nuclearNorm R = Matrix.trace (CFC.sqrt (Rᵀ * R)) := by
  have hG : (Rᵀ * R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  have hN : nuclearNorm R = ∑ i : Fin (Fintype.card (Fin J)),
      (Matrix.toEuclideanLin R).singularValues i := by
    rw [Fintype.card_fin]
    exact nuclear_sum n J R
  rw [hN, trace_sqrt J _ hG]
  simp only [Matrix.IsHermitian.eigenvalues, Matrix.IsHermitian.eigenvalues₀,
    gram_map]
  simp only [LinearMap.singularValues_fin (Matrix.toEuclideanLin R)
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin J))]
  let e : Fin (Fintype.card (Fin J)) ≃ Fin J := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (Equiv.sum_comp e.symm
    (fun i => Real.sqrt ((Matrix.toEuclideanLin R).isSymmetric_adjoint_comp_self.eigenvalues
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin J)) i))).symm
private theorem quarter_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num [Real.sqrt_eq_rpow]
private theorem quarter_weights (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (t / s) ^ (1 / 4 : ℝ) * (s / t) ^ (1 / 4 : ℝ) = 1 ∧
    s * ((t / s) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (s * t) ∧
    t * ((s / t) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (s * t) := by
  have hsn : s ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have htn : t ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.div_rpow ht.le hs.le, Real.div_rpow hs.le ht.le]
    field_simp
  · rw [quarter_sq _ (div_nonneg ht.le hs.le), Real.sqrt_div ht.le,
      Real.sqrt_mul hs.le]
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.2 hs).ne').2
    nlinarith [congrArg (fun x => x * Real.sqrt t) (Real.sq_sqrt hs.le)]
  · rw [quarter_sq _ (div_nonneg hs.le ht.le), Real.sqrt_div hs.le,
      Real.sqrt_mul hs.le]
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.2 ht).ne').2
    nlinarith [congrArg (fun x => x * Real.sqrt s) (Real.sq_sqrt ht.le)]
private theorem column_energy (n K : ℕ) (U : Matrix (Fin n) (Fin K) ℝ)
    (hU : Uᵀ * U = 1) (σ : Fin K → ℝ) (hσ : ∀ k, 0 ≤ σ k) (c : ℝ)
    (k : Fin K) :
    (∑ i, (c • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))) i k ^ 2) =
      c ^ 2 * σ k := by
  have hcol : ∑ i, U i k ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using congrArg (fun A => A k k) hU
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, mul_pow]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hcol, Real.sq_sqrt (hσ k), one_mul]
private theorem row_energy (J K : ℕ) (V : Matrix (Fin K) (Fin J) ℝ)
    (hV : V * Vᵀ = 1) (σ : Fin K → ℝ) (hσ : ∀ k, 0 ≤ σ k) (c : ℝ)
    (k : Fin K) :
    (∑ j, (c • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)) k j ^ 2) =
      c ^ 2 * σ k := by
  have hrow : ∑ j, V k j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using congrArg (fun A => A k k) hV
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hrow, Real.sq_sqrt (hσ k), mul_one]
private theorem svd_nuclear (n J K : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (U : Matrix (Fin n) (Fin K) ℝ) (σ : Fin K → ℝ)
    (V : Matrix (Fin K) (Fin J) ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1)
    (hR : R = U * Matrix.diagonal σ * V) : nuclearNorm R = ∑ k, σ k := by
  have hsq : (Vᵀ * Matrix.diagonal σ * V) * (Vᵀ * Matrix.diagonal σ * V) = Rᵀ * R := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      _ = Vᵀ * Matrix.diagonal σ * (V * Vᵀ) * Matrix.diagonal σ * V := by
        simp only [Matrix.mul_assoc]
      _ = Vᵀ * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * V := by rw [hU, hV]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hpos : 0 ≤ Vᵀ * Matrix.diagonal σ * V := by
    apply Matrix.PosSemidef.nonneg
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hσ).conjTranspose_mul_mul_same V
  rw [nuclear_trace, CFC.sqrt_unique hsq hpos, Matrix.trace_mul_cycle]
  rw [hV, Matrix.one_mul, Matrix.trace_diagonal]
private theorem svd_reconstruct (n J K : ℕ) (U : Matrix (Fin n) (Fin K) ℝ)
    (σ : Fin K → ℝ) (V : Matrix (Fin K) (Fin J) ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (a b : ℝ) (hab : a * b = 1) :
    (a • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))) *
      (b • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)) =
        U * Matrix.diagonal σ * V := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hd : (fun k => Real.sqrt (σ k) * Real.sqrt (σ k)) = σ :=
    funext fun k => Real.mul_self_sqrt (hσ k)
  rw [hd]
private theorem svd_rowsSq (n J K : ℕ) (U : Matrix (Fin n) (Fin K) ℝ)
    (σ : Fin K → ℝ) (V : Matrix (Fin K) (Fin J) ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1) (a b : ℝ) :
    Domains.Biology.Omics.ZINBWaVE.rowsSq
        (a • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))) none = a ^ 2 * ∑ k, σ k ∧
    Domains.Biology.Omics.ZINBWaVE.rowsSq
        (b • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)) none = b ^ 2 * ∑ k, σ k := by
  simp only [Domains.Biology.Omics.ZINBWaVE.rowsSq, reduceCtorEq, ↓reduceIte]
  constructor
  · rw [Finset.sum_comm]
    simp only [column_energy n K U hU σ hσ a, Finset.mul_sum]
  · simp only [row_energy J K V hV σ hσ b, Finset.mul_sum]
private theorem svd_weighted (n J K : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (U : Matrix (Fin n) (Fin K) ℝ) (σ : Fin K → ℝ)
    (V : Matrix (Fin K) (Fin J) ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1)
    (hR : R = U * Matrix.diagonal σ * V) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let S := (t / s) ^ (1 / 4 : ℝ) • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
    let T := (s / t) ^ (1 / 4 : ℝ) • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
    R = S * T ∧ factorPenalty s t S T = Real.sqrt (s * t) * nuclearNorm R := by
  obtain ⟨hab, ha, hb⟩ := quarter_weights s t hs ht
  refine ⟨hR.trans (svd_reconstruct n J K U σ V hσ _ _ hab).symm, ?_⟩
  obtain ⟨hS, hT⟩ := svd_rowsSq n J K U σ V hσ hU hV
    ((t / s) ^ (1 / 4 : ℝ)) ((s / t) ^ (1 / 4 : ℝ))
  rw [factorPenalty, hS, hT, ← mul_assoc, ← mul_assoc, ha, hb,
    svd_nuclear n J K R U σ V hσ hU hV hR]
  ring
private theorem balanced_scalings (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x / y) ^ (1 / 4 : ℝ) * (y / x) ^ (1 / 4 : ℝ) = 1 ∧
    ((x / y) ^ (1 / 4 : ℝ)) ^ 2 / x = 1 / Real.sqrt (x * y) ∧
    ((y / x) ^ (1 / 4 : ℝ)) ^ 2 / y = 1 / Real.sqrt (x * y) := by
  refine ⟨(quarter_weights y x hy hx).1, ?_, ?_⟩
  · rw [quarter_sq _ (div_nonneg hx.le hy.le), Real.sqrt_div hx.le, Real.sqrt_mul hx.le]
    field_simp
    exact Real.sq_sqrt hx.le
  · rw [quarter_sq _ (div_nonneg hy.le hx.le), Real.sqrt_div hy.le, Real.sqrt_mul hx.le]
    field_simp
    exact Real.sq_sqrt hy.le
private theorem svd_balanced (n J K : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (U : Matrix (Fin n) (Fin K) ℝ) (σ : Fin K → ℝ)
    (V : Matrix (Fin K) (Fin J) ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (hU : Uᵀ * U = 1) (hV : V * Vᵀ = 1)
    (hR : R = U * Matrix.diagonal σ * V) (ε : ℝ) (hn : 0 < n) (hJ : 0 < J) :
    let W := ((n : ℝ) / (J : ℝ)) ^ (1 / 4 : ℝ) •
      (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
    let α := ((J : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) •
      (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
    R = W * α ∧ balancedFactorPenalty ε W α =
      ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R ∧
    ∀ k, (∑ i, W i k ^ 2) / (n : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ)) ∧
      (∑ j, α k j ^ 2) / (J : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ)) := by
  obtain ⟨hab, ha, hb⟩ := balanced_scalings (n : ℝ) (J : ℝ)
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hJ)
  refine ⟨hR.trans (svd_reconstruct n J K U σ V hσ _ _ hab).symm, ?_, ?_⟩
  · obtain ⟨hW, hα⟩ := svd_rowsSq n J K U σ V hσ hU hV
      (((n : ℝ) / (J : ℝ)) ^ (1 / 4 : ℝ)) (((J : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ))
    rw [balancedFactorPenalty, hW, hα, mul_div_right_comm, mul_div_right_comm,
      ha, hb, svd_nuclear n J K R U σ V hσ hU hV hR]
    ring
  · intro k
    rw [column_energy n K U hU σ hσ, row_energy J K V hV σ hσ,
      mul_div_right_comm, mul_div_right_comm, ha, hb]
    constructor <;> ring
private theorem rowsSq_trace (n K : ℕ) (A : Matrix (Fin n) (Fin K) ℝ) :
    rowsSq A none = (Aᵀ * A).trace := by
  simp only [rowsSq, reduceCtorEq, ↓reduceIte, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  exact Finset.sum_comm
private theorem rowsSq_right_orthogonal (n J : ℕ) (A : Matrix (Fin n) (Fin J) ℝ)
    (P : Matrix (Fin J) (Fin J) ℝ) (hP : P * Pᵀ = 1) :
    rowsSq (A * P) none = rowsSq A none := by
  rw [rowsSq_trace, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P, hP, Matrix.one_mul, ← rowsSq_trace]
private theorem trace_amgm (n J : ℕ) (B : Matrix (Fin n) (Fin J) ℝ)
    (C : Matrix (Fin J) (Fin n) ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Real.sqrt (s * t) * (B * C).trace ≤ factorPenalty s t B C := by
  have h (x y : ℝ) : Real.sqrt (s * t) * (x * y) ≤ (s * x ^ 2 + t * y ^ 2) / 2 := by
    rw [Real.sqrt_mul hs.le]
    nlinarith [sq_nonneg (Real.sqrt s * x - Real.sqrt t * y),
      congrArg (fun z => z * x ^ 2) (Real.sq_sqrt hs.le),
      congrArg (fun z => z * y ^ 2) (Real.sq_sqrt ht.le)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h (B i j) (C j i)
  have hC : (∑ i : Fin n, ∑ j : Fin J, C j i ^ 2) = rowsSq C none := by
    simp only [rowsSq, reduceCtorEq, ↓reduceIte]
    exact Finset.sum_comm
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [hC] at hh
  simpa only [factorPenalty, rowsSq, reduceCtorEq, ↓reduceIte, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Finset.mul_sum] using hh
private theorem spectral_data (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    ∃ (P : Matrix (Fin J) (Fin J) ℝ) (σ : Fin J → ℝ),
      Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      (R * P)ᵀ * (R * P) = Matrix.diagonal (fun i => σ i ^ 2) ∧
      nuclearNorm R = ∑ i, σ i := by
  have hG : (Rᵀ * R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  let P : Matrix (Fin J) (Fin J) ℝ := hG.isHermitian.eigenvectorUnitary
  let σ : Fin J → ℝ := fun i => Real.sqrt (hG.isHermitian.eigenvalues i)
  have hP : Pᵀ * P = 1 := by
    simpa only [P, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hP' : P * Pᵀ = 1 := by
    simpa only [P, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.star_eq_conjTranspose, Unitary.coe_star] using
        Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  refine ⟨P, σ, hP, hP', fun i => Real.sqrt_nonneg _, ?_, ?_⟩
  · have hd := hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] at hd
    rw [Matrix.transpose_mul]
    calc
      _ = Pᵀ * (Rᵀ * R) * P := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => hG.isHermitian.eigenvalues i) := hd
      _ = _ := by
        congr 1
        ext i
        exact (Real.sq_sqrt (hG.eigenvalues_nonneg i)).symm
  · rw [nuclear_trace, trace_sqrt J _ hG]
private theorem contraction_of_gram (n J : ℕ) (U : Matrix (Fin n) (Fin J) ℝ)
    (d : Fin J → ℝ) (hU : Uᵀ * U = Matrix.diagonal d) (hd : ∀ i, d i ≤ 1) :
    ∀ x : EuclideanSpace ℝ (Fin J), ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖ := by
  intro x
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← LinearMap.comp_apply, ← gram_map, hU, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [one_mul, pow_two, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i))
private theorem adjoint_contraction (n J : ℕ) (U : Matrix (Fin n) (Fin J) ℝ)
    (hU : ∀ x : EuclideanSpace ℝ (Fin J), ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖) :
    ∀ y : EuclideanSpace ℝ (Fin n), ‖(Matrix.toEuclideanLin U).adjoint y‖ ≤ ‖y‖ := by
  intro y
  let z := (Matrix.toEuclideanLin U).adjoint y
  have h : ‖z‖ ^ 2 ≤ ‖y‖ * ‖z‖ := by
    calc
      _ = inner ℝ y (Matrix.toEuclideanLin U z) := by
        rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin U z‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU z) (norm_nonneg _)
  change ‖z‖ ≤ ‖y‖
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · rw [pow_two] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))
private theorem rowsSq_left_contraction (n J K : ℕ) (U : Matrix (Fin n) (Fin J) ℝ)
    (hU : ∀ x : EuclideanSpace ℝ (Fin J), ‖Matrix.toEuclideanLin U x‖ ≤ ‖x‖)
    (S : Matrix (Fin n) (Fin K) ℝ) : rowsSq (Uᵀ * S) none ≤ rowsSq S none := by
  have hk (k : Fin K) : ∑ i, (Uᵀ * S) i k ^ 2 ≤ ∑ i, S i k ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (adjoint_contraction n J U hU (WithLp.toLp 2 (fun i => S i k))) 2
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.norm_eq_abs, sq_abs] using h
  simp only [rowsSq, reduceCtorEq, ↓reduceIte]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => S i k ^ 2)]
  exact Finset.sum_le_sum fun k _ => hk k
private theorem normalized_gram (n J : ℕ) (A : Matrix (Fin n) (Fin J) ℝ)
    (σ : Fin J → ℝ) (hA : Aᵀ * A = Matrix.diagonal (fun i => σ i ^ 2)) :
    (A * Matrix.diagonal (fun i => (σ i)⁻¹))ᵀ *
        (A * Matrix.diagonal (fun i => (σ i)⁻¹)) =
      Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) ∧
    (A * Matrix.diagonal (fun i => (σ i)⁻¹))ᵀ * A = Matrix.diagonal σ := by
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hh : ∀ (d : Fin J → ℝ),
      Matrix.diagonal d * Aᵀ * A = Matrix.diagonal (fun i => d i * σ i ^ 2) := by
    intro d
    rw [Matrix.mul_assoc, hA, Matrix.diagonal_mul_diagonal]
  constructor
  · rw [← Matrix.mul_assoc, hh, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : σ i = 0 <;> simp [hi, pow_two]
  · rw [hh]
    congr 1
    ext i
    by_cases hi : σ i = 0 <;> simp [hi, pow_two]
private theorem factor_lower (n J K : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (S : Matrix (Fin n) (Fin K) ℝ) (T : Matrix (Fin K) (Fin J) ℝ)
    (hR : R = S * T) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Real.sqrt (s * t) * nuclearNorm R ≤ factorPenalty s t S T := by
  obtain ⟨P, σ, _, hP, _, hA, hN⟩ := spectral_data n J R
  let U := (R * P) * Matrix.diagonal (fun i => (σ i)⁻¹)
  obtain ⟨hU, hUA⟩ := normalized_gram n J (R * P) σ hA
  have hc := contraction_of_gram n J U _ hU (fun i => by split_ifs <;> norm_num)
  have hB := rowsSq_left_contraction n J K U hc S
  have hC := rowsSq_right_orthogonal K J T P hP
  have htrace : ((Uᵀ * S) * (T * P)).trace = nuclearNorm R := by
    rw [hN]
    calc
      _ = (Uᵀ * (R * P)).trace := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUA, Matrix.trace_diagonal]
  have h := trace_amgm J K (Uᵀ * S) (T * P) s t hs ht
  rw [htrace] at h
  apply h.trans
  dsimp only [factorPenalty]
  rw [hC]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hB hs.le) le_rfl) (by norm_num)
private theorem spectral_factors (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (P : Matrix (Fin J) (Fin J) ℝ) (σ : Fin J → ℝ) (hP : Pᵀ * P = 1)
    (hP' : P * Pᵀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hA : (R * P)ᵀ * (R * P) = Matrix.diagonal (fun i => σ i ^ 2)) :
    let X := R * P * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)
    let Y := Matrix.diagonal (fun i => Real.sqrt (σ i)) * Pᵀ
    R = X * Y ∧ rowsSq X none = ∑ i, σ i ∧ rowsSq Y none = ∑ i, σ i := by
  let A := R * P
  have hcol (i : Fin J) : ∑ a, A a i ^ 2 = σ i ^ 2 := by
    simpa only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      ← pow_two] using congrArg (fun B => B i i) hA
  have hzero (i : Fin J) (hi : σ i = 0) (a : Fin n) : A a i = 0 := by
    have h := Finset.single_le_sum (fun a _ => sq_nonneg (A a i)) (Finset.mem_univ a)
    rw [hcol, hi, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hAD : A * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹ * Real.sqrt (σ i)) = A := by
    ext a i
    rw [Matrix.mul_diagonal]
    by_cases hi : σ i = 0
    · simp only [hi, Real.sqrt_zero, inv_zero, mul_zero, hzero i hi a]
    · rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hσ i) (Ne.symm hi))), mul_one]
  have hXX :
      (A * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹))ᵀ *
        (A * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)) = Matrix.diagonal σ := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      _ = Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * (Aᵀ * A) *
          Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        by_cases hi : σ i = 0
        · simp [hi]
        · field_simp
          rw [Real.sq_sqrt (hσ i)]
          exact div_self hi
  have hDD :
      (Matrix.diagonal (fun i => Real.sqrt (σ i)))ᵀ *
        Matrix.diagonal (fun i => Real.sqrt (σ i)) = Matrix.diagonal σ := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hσ i)
  refine ⟨?_, ?_, ?_⟩
  · change R = (A * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)) *
      (Matrix.diagonal (fun i => Real.sqrt (σ i)) * Pᵀ)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A, Matrix.diagonal_mul_diagonal, hAD]
    simp only [A, Matrix.mul_assoc, hP', Matrix.mul_one]
  · rw [rowsSq_trace, hXX, Matrix.trace_diagonal]
  · rw [rowsSq_right_orthogonal _ _ _ _ (by simpa only [Matrix.transpose_transpose] using hP),
      rowsSq_trace, hDD, Matrix.trace_diagonal]
private theorem factor_attained (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∃ (K : ℕ) (S : Matrix (Fin n) (Fin K) ℝ) (T : Matrix (Fin K) (Fin J) ℝ),
      R = S * T ∧ Real.sqrt (s * t) * nuclearNorm R = factorPenalty s t S T := by
  obtain ⟨P, σ, hP, hP', hσ, hA, hN⟩ := spectral_data n J R
  obtain ⟨hXY, hX, hY⟩ := spectral_factors n J R P σ hP hP' hσ hA
  let X := R * P * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)
  let Y := Matrix.diagonal (fun i => Real.sqrt (σ i)) * Pᵀ
  obtain ⟨hab, ha, hb⟩ := quarter_weights s t hs ht
  refine ⟨J, (t / s) ^ (1 / 4 : ℝ) • X, (s / t) ^ (1 / 4 : ℝ) • Y, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hab, one_smul]
    exact hXY
  · have hsmul (a b : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) (c : ℝ) :
        rowsSq (c • M) none = c ^ 2 * rowsSq M none := by
      simp only [rowsSq, reduceCtorEq, ↓reduceIte, Matrix.smul_apply,
        smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [factorPenalty, hsmul, hsmul, hX, hY, ← mul_assoc, ← mul_assoc, ha, hb, hN]
    ring
private theorem factor_minimum (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IsLeast {c : ℝ | ∃ (K : ℕ) (S : Matrix (Fin n) (Fin K) ℝ)
      (T : Matrix (Fin K) (Fin J) ℝ), R = S * T ∧ c = factorPenalty s t S T}
        (Real.sqrt (s * t) * nuclearNorm R) := by
  refine ⟨factor_attained n J R s t hs ht, ?_⟩
  rintro c ⟨K, S, T, hR, rfl⟩
  exact factor_lower n J K R S T hR s t hs ht
private theorem factor_balanced (n J K : ℕ) (ε : ℝ)
    (W : Matrix (Fin n) (Fin K) ℝ) (α : Matrix (Fin K) (Fin J) ℝ) :
    factorPenalty (ε / (n : ℝ)) (ε / (J : ℝ)) W α = balancedFactorPenalty ε W α := by
  unfold factorPenalty balancedFactorPenalty
  ring
private theorem balanced_minimum (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ)
    (ε : ℝ) (hn : 0 < n) (hJ : 0 < J) (hε : 0 < ε) :
    IsLeast {c : ℝ | ∃ (K : ℕ) (W : Matrix (Fin n) (Fin K) ℝ)
      (α : Matrix (Fin K) (Fin J) ℝ), R = W * α ∧ c = balancedFactorPenalty ε W α}
        (ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R) := by
  have hcoef : Real.sqrt ((ε / (n : ℝ)) * (ε / (J : ℝ))) =
      ε / Real.sqrt ((n : ℝ) * (J : ℝ)) := by
    have h : (ε / (n : ℝ)) * (ε / (J : ℝ)) = ε ^ 2 / ((n : ℝ) * (J : ℝ)) := by ring
    rw [h, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le]
  simpa only [factor_balanced, hcoef] using
    factor_minimum n J R (ε / (n : ℝ)) (ε / (J : ℝ))
      (div_pos hε (Nat.cast_pos.mpr hn)) (div_pos hε (Nat.cast_pos.mpr hJ))

/-- **Nuclear-norm form of the ZINB-WaVE factor penalty.** For every finite real
`n × J` matrix `R`, its nuclear norm is `tr (sqrt (Rᵀ R))`. For `s, t > 0`, the
minimum of `(s ‖S‖_F² + t ‖T‖_F²) / 2` over `R = S T` is
`sqrt (s t) * nuclearNorm R`. The minimum ranges over all finite factor widths
`K`; `IsLeast` asserts both attainment and the lower bound.

For any thin SVD `R = U diag(σ) V` with `min n J` directions, orthonormal columns
of `U`, orthonormal rows of `V`, and nonnegative singular values (zeros allowed),
the factors `(t/s)^(1/4) U diag(sqrt σ)` and
`(s/t)^(1/4) diag(sqrt σ) V` reconstruct `R` and attain this minimum.
For `n, J > 0` and `ε > 0`, the balanced penalty has minimum
`ε / sqrt (n J) * nuclearNorm R`, the specialization `s = ε/n`, `t = ε/J`.
It is attained by `W = (n/J)^(1/4) U diag(sqrt σ)` and
`α = (J/n)^(1/4) diag(sqrt σ) V`; for every direction `k`,
`(∑ i, W i k ^ 2)/n = (∑ j, α k j ^ 2)/J = σ k / sqrt (n J)`.
Here `rowsSq _ none` is the existing squared Frobenius norm and `CFC.sqrt` is
the positive semidefinite matrix square root.

Source: D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit and J.-P. Vert,
"A general and flexible method for signal extraction from single-cell RNA-seq
data", Nature Communications 9 (2018), 284, Methods, Lemma 1 and Corollary 1,
https://doi.org/10.1038/s41467-017-02554-5, PMCID PMC5773593. -/
public theorem nuclear_norm_factor_penalty
    (n J : ℕ) (R : Matrix (Fin n) (Fin J) ℝ) :
    nuclearNorm R = Matrix.trace (CFC.sqrt (Rᵀ * R)) ∧
    (∀ (s t : ℝ), 0 < s → 0 < t →
      IsLeast {c : ℝ | ∃ (K : ℕ) (S : Matrix (Fin n) (Fin K) ℝ)
          (T : Matrix (Fin K) (Fin J) ℝ), R = S * T ∧ c = factorPenalty s t S T}
        (Real.sqrt (s * t) * nuclearNorm R)) ∧
    (∀ (ε : ℝ), 0 < n → 0 < J → 0 < ε →
      IsLeast {c : ℝ | ∃ (K : ℕ) (W : Matrix (Fin n) (Fin K) ℝ)
          (α : Matrix (Fin K) (Fin J) ℝ),
          R = W * α ∧ c = balancedFactorPenalty ε W α}
        (ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R)) ∧
    (∀ (U : Matrix (Fin n) (Fin (min n J)) ℝ)
        (σ : Fin (min n J) → ℝ) (V : Matrix (Fin (min n J)) (Fin J) ℝ),
      (∀ k, 0 ≤ σ k) → Uᵀ * U = 1 → V * Vᵀ = 1 →
      R = U * Matrix.diagonal σ * V →
      (∀ (s t : ℝ), 0 < s → 0 < t →
        let S := (t / s) ^ (1 / 4 : ℝ) •
          (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
        let T := (s / t) ^ (1 / 4 : ℝ) •
          (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
        R = S * T ∧ factorPenalty s t S T = Real.sqrt (s * t) * nuclearNorm R) ∧
      (∀ (ε : ℝ), 0 < n → 0 < J → 0 < ε →
        let W := ((n : ℝ) / (J : ℝ)) ^ (1 / 4 : ℝ) •
          (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
        let α := ((J : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) •
          (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
        R = W * α ∧
        balancedFactorPenalty ε W α =
          ε / Real.sqrt ((n : ℝ) * (J : ℝ)) * nuclearNorm R ∧
        ∀ k : Fin (min n J),
          (∑ i, W i k ^ 2) / (n : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ)) ∧
          (∑ j, α k j ^ 2) / (J : ℝ) = σ k / Real.sqrt ((n : ℝ) * (J : ℝ))))
    := by
  refine ⟨nuclear_trace n J R, ?_, ?_, ?_⟩
  · intro s t hs ht
    exact factor_minimum n J R s t hs ht
  · intro ε hn hJ hε
    exact balanced_minimum n J R ε hn hJ hε
  · intro U σ V hσ hU hV hR
    constructor
    · intro s t hs ht
      exact svd_weighted n J (min n J) R U σ V hσ hU hV hR s t hs ht
    · intro ε hn hJ _
      exact svd_balanced n J (min n J) R U σ V hσ hU hV hR ε hn hJ

end WantedExt.Biology.ZINBWaVENuclearNormWanted
