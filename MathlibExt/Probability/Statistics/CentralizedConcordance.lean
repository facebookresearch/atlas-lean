/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.PCA
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral

/-!
# Centralized concordance of a finite data matrix

For a raw real matrix with at least two rows, at least three observations per row, and no
constant rows, center each row by its own mean and scale it to unit Euclidean length. The
resulting row Gram matrix consists of the signed empirical Pearson coefficients. The centralized
concordance index is the square of the largest singular value of this standardized matrix,
divided by its number of rows. Constant rows (including zero rows) are outside this model.

Source: Z. Han, J. Zhang, G. Sun, G. Liu and K. Huang, *A matrix rank based concordance index*,
BMC Genomics (2016), Methods, Propositions 1–2, doi:10.1186/s12864-016-2912-y.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.CentralizedConcordance

open Matrix
open Matrix.EckartYoungFrobenius

variable {n N : ℕ}

/-- Domain for empirical concordance: at least two raw real rows, at least three observations, and
two unequal entries in each row. In particular constant and zero rows are excluded. -/
structure Admissible (G : Matrix (Fin n) (Fin N) ℝ) : Prop where
  two_rows : 2 ≤ n
  three_samples : 3 ≤ N
  nonconstant : ∀ i, ∃ j k, G i j ≠ G i k

/-- Center each raw row by its own sample mean; a constant row becomes zero. -/
noncomputable abbrev centered (G : Matrix (Fin n) (Fin N) ℝ) := (PCA.center Gᵀ)ᵀ

/-- Euclidean length after subtracting the raw row's own mean; zero for a constant row. -/
noncomputable def length (G : Matrix (Fin n) (Fin N) ℝ) (i : Fin n) : ℝ :=
  √(∑ k, (centered G i k) ^ 2)

/-- Subtract each raw row's own mean and divide by its centered Euclidean length. A constant row,
including a zero row, returns zero and is not a unit standardized profile. -/
noncomputable def standardized (G : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  of fun i k => centered G i k / length G i

/-- Signed empirical Pearson coefficient from the unbiased sample covariance and the two sample
variances of raw rows. Its statistical interpretation needs at least two observations and two
nonconstant rows; a zero variance gives a totalized value of zero, not a correlation. -/
noncomputable def empiricalPearson (G : Matrix (Fin n) (Fin N) ℝ) (i j : Fin n) : ℝ :=
  let S := PCA.sampleCov Gᵀ
  S i j / (√(S i i) * √(S j j))

/-- Squared largest singular value of the row-standardized matrix divided by its row count. As a
concordance index of raw data this assumes at least two rows, at least three samples, and no
constant (hence no zero) rows. Outside that domain the formula is only totalized. -/
noncomputable def cci (G : Matrix (Fin n) (Fin N) ℝ) : ℝ :=
  (toEuclideanLin (standardized G)).singularValues 0 ^ 2 / n

private theorem length_pos {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (i : Fin n) :
    0 < length G i := by
  apply Real.sqrt_pos.mpr
  apply Finset.sum_pos' (fun j _ => sq_nonneg _)
  obtain ⟨j, k, hne⟩ := h.nonconstant i
  have : centered G i j ≠ 0 ∨ centered G i k ≠ 0 := by
    by_contra! hz
    apply hne
    obtain ⟨hj, hk⟩ := hz
    change G i j - PCA.colMean Gᵀ i = 0 at hj
    exact (sub_eq_zero.mp hj).trans (sub_eq_zero.mp hk).symm
  obtain h' | h' := this
  · exact ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero h'⟩
  · exact ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero h'⟩

private theorem length_sq (G : Matrix (Fin n) (Fin N) ℝ) (i : Fin n) :
    length G i ^ 2 = ∑ k, centered G i k ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For a raw matrix with at least two rows, at least three samples and no constant rows, each
unit-centered row sums to zero. -/
theorem sum_standardized {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (i : Fin n) :
    ∑ k, standardized G i k = 0 := by
  change ∑ k, PCA.center Gᵀ k i / length G i = 0
  rw [← Finset.sum_div, PCA.sum_center _ (by have := h.three_samples; omega), zero_div]

/-- For a raw matrix with at least two rows, at least three observations and no constant rows,
each unit-centered row has squared Euclidean length one. -/
theorem energy_standardized {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (i : Fin n) :
    ∑ k, standardized G i k ^ 2 = 1 := by
  simp only [standardized, of_apply, div_pow, ← Finset.sum_div, ← length_sq]
  exact div_self (pow_ne_zero _ (length_pos h i).ne')

/-- For `n ≥ 2` raw rows, all nonconstant, with at least three samples, the standardized matrix
has squared Frobenius norm `n`, not the raw matrix in general. A constant row would contribute
zero rather than one. -/
theorem frobSq_standardized {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    frobSq (standardized G) = n := by simp [frobSq, energy_standardized h]

private theorem cov_entry (G : Matrix (Fin n) (Fin N) ℝ) (i j : Fin n) :
    PCA.sampleCov Gᵀ i j = ((N : ℝ) - 1)⁻¹ * ∑ k, centered G i k * centered G j k :=
  PCA.sampleCov_apply _ _ _

/-- With at least two raw rows, all nonconstant, and at least three samples, the Gram matrix of
the unit centered rows equals the signed Pearson matrix computed from the raw sample covariance.
-/
theorem gram_eq_pearson {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (i j : Fin n) :
    (standardized G * (standardized G)ᵀ) i j = empiricalPearson G i j := by
  have hd : 0 < (N : ℝ) - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (show 1 < N by have := h.three_samples; omega)
  have hl (a : Fin n) : √(PCA.sampleCov Gᵀ a a) = √(((N : ℝ) - 1)⁻¹) * length G a := by
    rw [cov_entry, Real.sqrt_mul (inv_nonneg.mpr hd.le)]
    simp [length, sq]
  rw [empiricalPearson, hl, hl, cov_entry]
  simp only [Matrix.mul_apply, transpose_apply, standardized, of_apply, div_mul_div_comm,
    ← Finset.sum_div]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (inv_nonneg.mpr hd.le)]
  field_simp [(length_pos h i).ne', (length_pos h j).ne', hd.ne']

private theorem gram_psd (U : Matrix (Fin n) (Fin N) ℝ) : (U * Uᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U

/-- For at least two raw rows (all nonconstant) and at least three samples, the standardized row
Gram matrix is positive semidefinite, has unit diagonal and trace equal to the raw row count.
Constant rows are not admitted. -/
theorem gram_properties {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    let H := standardized G * (standardized G)ᵀ
    H.PosSemidef ∧ (∀ i, H i i = 1) ∧ H.trace = n := by
  dsimp only
  have hd (i : Fin n) : (standardized G * (standardized G)ᵀ) i i = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, ← sq] using energy_standardized h i
  exact ⟨gram_psd _, hd, by simp [Matrix.trace, Matrix.diag, hd]⟩

/-- For at least two raw rows, every row nonconstant, and at least three samples, the sample
covariance of the transposed standardized matrix is its row Gram divided by `N - 1`. -/
theorem covariance_standardized {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    PCA.sampleCov (standardized G)ᵀ = ((N : ℝ) - 1)⁻¹ • (standardized G * (standardized G)ᵀ) := by
  have hc : PCA.center (standardized G)ᵀ = (standardized G)ᵀ := by
    ext i j
    simp [PCA.center, PCA.colMean, sum_standardized h]
  rw [PCA.sampleCov, hc, transpose_transpose]

private theorem transfer_eigen {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] V) {t : ℝ} (ht : t ≠ 0)
    (he : Module.End.HasEigenvalue (B.comp A) t) : Module.End.HasEigenvalue (A.comp B) t := by
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have eq : B (A v) = t • v := hv.apply_eq_smul
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := A v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · change A (B (A v)) = _
    rw [eq, map_smul]
  · intro hz
    rw [hz, map_zero, eq_comm, smul_eq_zero] at eq
    exact eq.elim ht hv.2

private theorem right_eq (U : Matrix (Fin n) (Fin N) ℝ) :
    toEuclideanLin (Uᵀ * U) = (LinearMap.adjoint (toEuclideanLin U)).comp (toEuclideanLin U) := by
  let b (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
  change toLin (b N).toBasis (b N).toBasis (Uᵀ * U) = _
  rw [toLin_mul (b N).toBasis (b n).toBasis, ← conjTranspose_eq_transpose_of_trivial U,
    toLin_conjTranspose]
  rfl

private theorem left_eq (U : Matrix (Fin n) (Fin N) ℝ) :
    toEuclideanLin (U * Uᵀ) = (toEuclideanLin U).comp (LinearMap.adjoint (toEuclideanLin U)) := by
  let b (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
  change toLin (b n).toBasis (b n).toBasis (U * Uᵀ) = _
  rw [toLin_mul (b n).toBasis (b N).toBasis, ← conjTranspose_eq_transpose_of_trivial U,
    toLin_conjTranspose]
  rfl

private theorem top_dominates {p : ℕ} [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hm : M.IsHermitian) {t : ℝ} (ht : Module.End.HasEigenvalue (toEuclideanLin M) t) :
    t ≤ PCA.orderedEigenvalues hm 0 := by
  obtain ⟨i, hi⟩ := (isSymmetric_toEuclideanLin_iff.mpr hm).exists_eigenvalues_eq
    finrank_euclideanSpace_fin ht
  exact hi ▸ PCA.orderedEigenvalues_antitone hm (Fin.zero_le i)

private theorem top_eigen {p : ℕ} [NeZero p] {M : Matrix (Fin p) (Fin p) ℝ}
    (hm : M.IsHermitian) : Module.End.HasEigenvalue (toEuclideanLin M)
      (PCA.orderedEigenvalues hm 0) :=
  (isSymmetric_toEuclideanLin_iff.mpr hm).hasEigenvalue_eigenvalues finrank_euclideanSpace_fin 0

private theorem sq_top (U : Matrix (Fin n) (Fin N) ℝ) [NeZero n] [NeZero N] :
    (toEuclideanLin U).singularValues 0 ^ 2 =
      PCA.orderedEigenvalues (gram_psd U).isHermitian 0 := by
  let A := toEuclideanLin U
  let B := LinearMap.adjoint A
  let l := PCA.orderedEigenvalues (gram_psd U).isHermitian 0
  have es : Module.End.HasEigenvalue (B.comp A) (A.singularValues 0 ^ 2) := by
    simpa using A.hasEigenvalue_adjoint_comp_self_sq_singularValues
      (n := 0) (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos N)
  have el : Module.End.HasEigenvalue (A.comp B) l := left_eq U ▸ top_eigen (gram_psd U).isHermitian
  apply le_antisymm
  · by_cases hz : A.singularValues 0 ^ 2 = 0
    · exact hz ▸ PCA.orderedEigenvalues_nonneg (gram_psd U) 0
    · apply top_dominates
      rw [left_eq]
      exact transfer_eigen A B hz es
  · change l ≤ A.singularValues 0 ^ 2
    by_cases hz : l = 0
    · rw [hz]; exact sq_nonneg _
    · obtain ⟨i, hi⟩ := A.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq
        finrank_euclideanSpace_fin (transfer_eigen B A hz el)
      rw [← hi, A.sq_singularValues_of_lt finrank_euclideanSpace_fin (NeZero.pos N)]
      exact A.isSymmetric_adjoint_comp_self.eigenvalues_antitone _ (Fin.zero_le i)

/-- For `n ≥ 2` raw rows, all nonconstant, and `N ≥ 3` samples, the squared top singular value of
the unit-centered `n × N` matrix and the largest eigenvalue of its `n × n` row Gram give the same
index after division by `n`. -/
theorem cci_eq_gram {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    cci G = PCA.orderedEigenvalues (gram_properties h).1.isHermitian
      ⟨0, by have := h.two_rows; omega⟩ / n := by
  have : NeZero n := ⟨by have := h.two_rows; omega⟩
  have : NeZero N := ⟨by have := h.three_samples; omega⟩
  exact congrArg (· / (n : ℝ)) (sq_top (standardized G))

private theorem rayleigh_smul {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (w : Fin p → ℝ) :
    PCA.rayleigh (c • S) w = c * PCA.rayleigh S w := by
  simp [PCA.rayleigh, smul_mulVec, dotProduct_smul, mul_div_assoc]

private theorem top_smul {p : ℕ} [NeZero p] {S T : Matrix (Fin p) (Fin p) ℝ}
    (hs : S.IsHermitian) (ht : T.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (he : T = c • S) :
    PCA.orderedEigenvalues ht 0 = c * PCA.orderedEigenvalues hs 0 := by
  have bound {M : Matrix (Fin p) (Fin p) ℝ} (hm : M.IsHermitian)
      {w : EuclideanSpace ℝ (Fin p)} (hw : w ≠ 0) :=
    PCA.rayleigh_le_of_orthogonal hm 0 w hw (fun i hi => (Fin.not_lt_zero i hi).elim)
  have nz {M : Matrix (Fin p) (Fin p) ℝ} (hm : M.IsHermitian) : PCA.orderedEigenbasis hm 0 ≠ 0 :=
    (PCA.orderedEigenbasis hm).toBasis.ne_zero 0
  apply le_antisymm
  · rw [← PCA.rayleigh_orderedEigenbasis ht 0]
    conv_lhs => arg 1; rw [he]
    rw [rayleigh_smul]
    exact mul_le_mul_of_nonneg_left (bound hs (nz ht)) hc
  · have hb := bound ht (nz hs)
    conv at hb => lhs; arg 1; rw [he]
    rwa [rayleigh_smul, PCA.rayleigh_orderedEigenbasis] at hb

/-- For admissible raw data (at least two rows, at least three samples, and every row
nonconstant), CCI is the fraction of variance explained by the first component of the transposed
matrix of unit centered rows, not of the unstandardized raw samples. -/
theorem cci_eq_varianceExplained {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    cci G = PCA.varianceExplained (standardized G)ᵀ 1 := by
  have : NeZero n := ⟨by have := h.two_rows; omega⟩
  have hd : 0 < (N : ℝ) - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (show 1 < N by have := h.three_samples; omega)
  have hs := PCA.sampleCov_isHermitian (standardized G)ᵀ
  have he := top_smul (gram_properties h).1.isHermitian hs (inv_nonneg.mpr hd.le)
    (covariance_standardized h)
  have filt : (Finset.univ.filter fun i : Fin n => i.val < 1) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi => Fin.ext (by simpa using Nat.lt_one_iff.mp hi), fun hi => by simp [hi]⟩
  rw [cci_eq_gram h, PCA.varianceExplained, filt, Finset.sum_singleton, he]
  have tr : (PCA.sampleCov (standardized G)ᵀ).trace = ((N : ℝ) - 1)⁻¹ * n := by
    rw [covariance_standardized h, trace_smul, (gram_properties h).2.2, smul_eq_mul]
  rw [tr]
  exact (mul_div_mul_left _ _ (inv_ne_zero hd.ne')).symm

private theorem rank_range (U : Matrix (Fin n) (Fin N) ℝ) :
    Module.finrank ℝ (toEuclideanLin U).range = U.rank :=
  (U.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis).symm

private theorem energy_spectrum (U : Matrix (Fin n) (Fin N) ℝ) :
    frobSq U = ∑ k ∈ Finset.range U.rank, (toEuclideanLin U).singularValues k ^ 2 := by
  rw [frobSq_eq_sum_sq_singularSeq]
  change ∑ k ∈ (toEuclideanLin U).singularValues.support, _ = _
  rw [LinearMap.support_singularValues, rank_range]
  rfl

private theorem rank_pos {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    0 < (standardized G).rank := by
  have he := energy_spectrum (standardized G)
  rw [frobSq_standardized h] at he
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at he
  have := h.two_rows
  omega

/-- For at least two raw rows, all nonconstant, and at least three samples, the index computed
from their unit-centered matrix is positive and at most one; its reciprocal-rank lower bound uses
the rank of the unit centered matrix, not raw rank. -/
theorem cci_bounds {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    0 < cci G ∧ cci G ≤ 1 ∧ ((standardized G).rank : ℝ)⁻¹ ≤ cci G := by
  let U := standardized G
  let s := (toEuclideanLin U).singularValues
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := h.two_rows; omega)
  have hr : 0 < U.rank := rank_pos h
  have e : (n : ℝ) = ∑ k ∈ Finset.range U.rank, s k ^ 2 :=
    (frobSq_standardized h).symm.trans (energy_spectrum U)
  have hp : 0 < s 0 := ((toEuclideanLin U).singularValues_pos_iff_lt_finrank_range).mpr
    (by rw [rank_range]; exact hr)
  change 0 < s 0 ^ 2 / n ∧ s 0 ^ 2 / n ≤ 1 ∧ _ ≤ s 0 ^ 2 / n
  refine ⟨by positivity, (div_le_one hn).mpr ?_, ?_⟩
  · rw [e]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (s j)) (Finset.mem_range.mpr hr)
  · have hu := Finset.sum_le_card_nsmul (Finset.range U.rank) (fun k => s k ^ 2) (s 0 ^ 2)
        fun k _ => pow_le_pow_left₀ ((toEuclideanLin U).singularValues_nonneg _)
          ((toEuclideanLin U).singularValues_antitone (Nat.zero_le _)) _
    rw [← e, Finset.card_range, nsmul_eq_mul] at hu
    have hrr : (0 : ℝ) < U.rank := by exact_mod_cast hr
    change (U.rank : ℝ)⁻¹ ≤ _
    rw [inv_le_iff_one_le_mul₀ hrr, mul_comm, ← mul_div_assoc, one_le_div hn]
    exact hu

/-- For at least two raw rows, each nonconstant, and at least three observations, CCI is one
exactly when the unit-centered matrix has rank one. This is not a criterion for the raw matrix to
have rank one. -/
theorem cci_eq_one_iff_rank {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    cci G = 1 ↔ (standardized G).rank = 1 := by
  let U := standardized G
  let s := (toEuclideanLin U).singularValues
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.two_rows; omega)
  have he : (n : ℝ) = ∑ k ∈ Finset.range U.rank, s k ^ 2 :=
    (frobSq_standardized h).symm.trans (energy_spectrum U)
  change s 0 ^ 2 / n = 1 ↔ U.rank = 1
  rw [div_eq_one_iff_eq hn]
  constructor
  · intro heq
    have hp := rank_pos h
    by_contra hne
    have hr : 1 < U.rank := by change 0 < U.rank at hp; omega
    have hs : 0 < s 1 := ((toEuclideanLin U).singularValues_pos_iff_lt_finrank_range).mpr
      (by rw [rank_range]; exact hr)
    have hsub : Finset.range 2 ⊆ Finset.range U.rank := Finset.range_mono hr
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i => s i ^ 2)
      (fun i _ _ => sq_nonneg _)
    rw [← he] at hb
    simp [Finset.sum_range_succ] at hb
    nlinarith [sq_pos_of_pos hs]
  · intro hr
    simpa [hr] using he.symm

/-- Signed row factorization of a matrix: each row is a sign times the designated reference row.
This is an algebraic condition, also defined for matrices with zero rows. -/
def SignedRows (U : Matrix (Fin n) (Fin N) ℝ) (r : Fin n) : Prop :=
  ∃ s : Fin n → ℝ, (∀ i, |s i| = 1) ∧ U = vecMulVec s (U r)

private lemma sum_sq_scaled (v : Fin N → ℝ) (s : ℝ) :
    ∑ k, (s * v k) ^ 2 = s ^ 2 * ∑ k, v k ^ 2 := by simp [mul_pow, Finset.mul_sum]

private lemma signed_of_pearson {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (r : Fin n)
    (hp : ∀ i, |empiricalPearson G i r| = 1) : SignedRows (standardized G) r := by
  let U := standardized G
  refine ⟨fun i => empiricalPearson G i r, hp, ?_⟩
  ext i k
  let p := empiricalPearson G i r
  have hp2 : p ^ 2 = 1 := by
    rw [← sq_abs, show |p| = 1 from hp i, one_pow]
  have dot : (∑ j, U i j * U r j) = p := gram_eq_pearson h i r
  have ez : ∑ j, (U i j - p * U r j) ^ 2 = 0 := by
    calc
      _ = ∑ j, ((U i j)^2 + p^2 * (U r j)^2 - (2*p) * (U i j * U r j)) := by
        apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          dot, energy_standardized h, energy_standardized h]
        nlinarith
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp ez k (Finset.mem_univ _)
  change U i k = p * U r k
  nlinarith [sq_nonneg (U i k - p * U r k)]

/-- For at least two raw rows, each nonconstant, and at least three observations, every absolute
empirical Pearson coefficient equals one iff the unit-centered rows are signed copies of any
chosen reference row. -/
theorem perfect_iff_signed {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (r : Fin n) :
    (∀ i j, |empiricalPearson G i j| = 1) ↔ SignedRows (standardized G) r := by
  refine ⟨fun hp => signed_of_pearson h r (fun i => hp i r), ?_⟩
  rintro ⟨s, hs, he⟩ i j
  have row (a k) : standardized G a k = s a * standardized G r k := congrFun (congrFun he a) k
  rw [← gram_eq_pearson h]
  have e : (standardized G * (standardized G)ᵀ) i j =
      (s i * s j) * ∑ k, standardized G r k ^ 2 := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change standardized G i k * standardized G j k = _
    rw [row i k, row j k]; ring
  rw [e, energy_standardized h, mul_one, abs_mul, hs, hs, one_mul]

/-- For at least two raw rows, each nonconstant, and at least three observations, their
unit-centered matrix has rank one exactly when its rows are signed copies of a chosen row. An
all-zero standardized matrix is not admissible. -/
theorem signed_iff_rank {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) (r : Fin n) :
    SignedRows (standardized G) r ↔ (standardized G).rank = 1 := by
  let U := standardized G
  constructor
  · rintro ⟨s, _, he⟩
    have hle : U.rank ≤ 1 := (congrArg Matrix.rank he).le.trans (rank_vecMulVec_le _ _)
    exact Nat.le_antisymm hle (rank_pos h)
  · intro hr
    let W := Submodule.span ℝ (Set.range U.row)
    let v (i : Fin n) : W := ⟨U.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hdim : Module.finrank ℝ W = 1 := (rank_eq_finrank_span_row U).symm.trans hr
    have hn : v r ≠ 0 := by
      intro hz
      have hz' := congrArg Subtype.val hz
      have ez : ∀ k, U r k = 0 := fun k => congrFun hz' k
      have he : ∑ k, U r k ^ 2 = 1 := energy_standardized h r
      simp [ez] at he
    choose s hs using (finrank_eq_one_iff_of_ne_zero' (v r) hn).mp hdim
    let a := fun i => s (v i)
    have row (i k) : a i * U r k = U i k := congrFun (congrArg Subtype.val (hs (v i))) k
    refine ⟨a, fun i => ?_, ?_⟩
    · have he := sum_sq_scaled (U r) (a i)
      have ei : ∑ k, U i k ^ 2 = 1 := energy_standardized h i
      have er : ∑ k, U r k ^ 2 = 1 := energy_standardized h r
      simp only [row, ei, er, mul_one] at he
      rcases sq_eq_one_iff.mp he.symm with hi | hi <;> simp [hi]
    · ext i k
      exact (row i k).symm

/-- With at least two raw rows, all nonconstant, and at least three observations, CCI equals one
iff every pair of raw rows has perfect absolute sample Pearson correlation. -/
theorem cci_eq_one_iff_perfect {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    cci G = 1 ↔ ∀ i j, |empiricalPearson G i j| = 1 := by
  let r : Fin n := ⟨0, by have := h.two_rows; omega⟩
  exact (cci_eq_one_iff_rank h).trans ((perfect_iff_signed h r).trans (signed_iff_rank h r)).symm

/-- For at least two raw rows, all nonconstant, at least three samples and perfect absolute
Pearson correlation between all pairs, every raw row is a nonzero multiple of any reference raw
row plus a constant offset. -/
theorem raw_affine_of_perfect {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (hp : ∀ i j, |empiricalPearson G i j| = 1) (r : Fin n) :
    ∃ a b : Fin n → ℝ, (∀ i, a i ≠ 0) ∧ ∀ i k, G i k = a i * G r k + b i := by
  obtain ⟨s, hs, he⟩ := (perfect_iff_signed h r).mp hp
  let a := fun i => s i * length G i / length G r
  refine ⟨a, fun i => PCA.colMean Gᵀ i - a i * PCA.colMean Gᵀ r, fun i => ?_, fun i k => ?_⟩
  · have hsi : s i ≠ 0 := by intro hz; simpa [hz] using hs i
    exact div_ne_zero (mul_ne_zero hsi (length_pos h i).ne') (length_pos h r).ne'
  · have hv := congrFun (congrFun he i) k
    change (G i k - PCA.colMean Gᵀ i) / length G i =
      s i * ((G r k - PCA.colMean Gᵀ r) / length G r) at hv
    field_simp [(length_pos h i).ne', (length_pos h r).ne'] at hv
    dsimp only [a]
    field_simp [(length_pos h r).ne']
    linear_combination hv

/-- For at least two raw rows, each nonconstant, and at least three samples, perfect absolute
Pearson correlation of every pair implies raw rank at most two. Unlike rank one of the
unit-centered matrix, raw rank need not reach its upper bound. -/
theorem raw_rank_le_two {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (hp : ∀ i j, |empiricalPearson G i j| = 1) : G.rank ≤ 2 := by
  let r : Fin n := ⟨0, by have := h.two_rows; omega⟩
  obtain ⟨a, b, _, he⟩ := raw_affine_of_perfect h hp r
  let ones : Fin N → ℝ := fun _ => 1
  have hd : G = vecMulVec a (G r) + vecMulVec b ones := by
    ext i k; simpa [vecMulVec, ones] using he i k
  calc
    G.rank = (vecMulVec a (G r) + vecMulVec b ones).rank := congrArg Matrix.rank hd
    _ ≤ _ := rank_add_le _ _
    _ ≤ 2 := add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _)

/-- For at least two raw rows, each nonconstant, and at least three samples, if all pairs have
perfect absolute Pearson correlation, the two leading **raw** squared singular values exhaust the
positive raw Frobenius energy. This is not a converse and is not the definition of CCI, which
instead uses the unit-centered matrix. -/
theorem raw_top_two_ratio {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (hp : ∀ i j, |empiricalPearson G i j| = 1) :
    ((toEuclideanLin G).singularValues 0 ^ 2 + (toEuclideanLin G).singularValues 1 ^ 2) /
      frobSq G = 1 := by
  let r : Fin n := ⟨0, by have := h.two_rows; omega⟩
  obtain ⟨j, k, hjk⟩ := h.nonconstant r
  have ex : ∃ t, G r t ≠ 0 := by by_contra! hz; exact hjk ((hz j).trans (hz k).symm)
  obtain ⟨t, ht⟩ := ex
  have pos : 0 < frobSq G := Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun z _ => sq_nonneg _)
    ⟨r, Finset.mem_univ _, Finset.sum_pos' (fun z _ => sq_nonneg _) ⟨t, Finset.mem_univ _,
      sq_pos_of_ne_zero ht⟩⟩
  rw [div_eq_one_iff_eq pos.ne', energy_spectrum]
  have hb := raw_rank_le_two h hp
  let s := (toEuclideanLin G).singularValues
  have hz {i : ℕ} (hi : G.rank ≤ i) : s i = 0 :=
    ((toEuclideanLin G).singularValues_eq_zero_iff_le_finrank_range).mpr
      ((rank_range G).symm ▸ hi)
  have he : ∑ k ∈ Finset.range G.rank, s k ^ 2 = ∑ k ∈ Finset.range 2, s k ^ 2 :=
    Finset.sum_subset (Finset.range_mono hb) (fun i _ hi => by
      rw [hz (Nat.le_of_not_gt (fun hl => hi (Finset.mem_range.mpr hl))), zero_pow (by decide)])
  exact he.trans (by simp [Finset.sum_range_succ, s]) |>.symm

/-- Independent affine transformations of raw rows. A zero scale makes that row constant,
regardless of its raw entries. -/
def affineRows (G : Matrix (Fin n) (Fin N) ℝ) (a b : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  of fun i k => a i * G i k + b i

/-- Rowwise affine changes with nonzero scales preserve admissibility of raw matrices with at
least two rows, all nonconstant, and at least three observations; offsets are unrestricted. -/
theorem admissible_affine {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (b : Fin n → ℝ) : Admissible (affineRows G a b) := by
  refine ⟨h.two_rows, h.three_samples, fun i => ?_⟩
  obtain ⟨j, k, hjk⟩ := h.nonconstant i
  exact ⟨j, k, fun he => hjk (mul_left_cancel₀ (ha i) (add_right_cancel he))⟩

private theorem center_affine {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (a b : Fin n → ℝ) (i k) : centered (affineRows G a b) i k = a i * centered G i k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := h.three_samples; omega)
  simp [centered, PCA.center, PCA.colMean, affineRows, Finset.sum_add_distrib, ← Finset.mul_sum,
    nsmul_eq_mul]
  field_simp [hn]; ring

private theorem unit_affine {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (a b : Fin n → ℝ) (i k) : standardized (affineRows G a b) i k =
      a i / |a i| * standardized G i k := by
  have hl : length (affineRows G a b) i = |a i| * length G i := by
    simp only [length, center_affine h, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  change centered (affineRows G a b) i k / length (affineRows G a b) i = _
  rw [center_affine h, hl, mul_div_mul_comm]; rfl

private theorem abs_sign {a : ℝ} (h : a ≠ 0) : abs (a / |a|) = 1 := by simp [abs_div, h]

/-- For at least two raw rows, each nonconstant, and at least three samples, arbitrary offsets and
nonzero row scales preserve absolute empirical Pearson correlation. A negative scale may reverse
signed correlation. -/
theorem abs_pearson_affine {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (b : Fin n → ℝ) (i j : Fin n) :
    |empiricalPearson (affineRows G a b) i j| = |empiricalPearson G i j| := by
  rw [← gram_eq_pearson (admissible_affine h ha b), ← gram_eq_pearson h]
  simp only [Matrix.mul_apply, transpose_apply, unit_affine h]
  simp_rw [mul_mul_mul_comm (a i / _) _ (a j / _)]
  rw [← Finset.mul_sum, abs_mul, abs_mul, abs_sign (ha i), abs_sign (ha j), one_mul, one_mul]

private theorem sq_top_right (U : Matrix (Fin n) (Fin N) ℝ) [NeZero N] :
    (toEuclideanLin U).singularValues 0 ^ 2 =
      PCA.orderedEigenvalues (show (Uᵀ * U).IsHermitian by
        simpa only [transpose_transpose] using (gram_psd Uᵀ).isHermitian) 0 := by
  rw [(toEuclideanLin U).sq_singularValues_of_lt finrank_euclideanSpace_fin (NeZero.pos N)]
  unfold PCA.orderedEigenvalues
  congr 1
  exact (right_eq U).symm

/-- For admissible raw data with at least two rows, all nonconstant, and at least three samples,
arbitrary offsets and nonzero row scales preserve CCI of the unit-centered profiles, not raw rank.
-/
theorem cci_affine {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (b : Fin n → ℝ) : cci (affineRows G a b) = cci G := by
  have : NeZero N := ⟨by have := h.three_samples; omega⟩
  let U := standardized G
  let V := standardized (affineRows G a b)
  have he : Vᵀ * V = Uᵀ * U := by
    ext j k
    simp only [V, U, Matrix.mul_apply, transpose_apply, unit_affine h]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_mul_mul_comm, ← sq, ← sq_abs, abs_sign (ha i), one_pow, one_mul]
  change (toEuclideanLin V).singularValues 0 ^ 2 / n = (toEuclideanLin U).singularValues 0 ^ 2 / n
  rw [sq_top_right, sq_top_right]
  congr 2

/-- For raw real data with at least two rows, at least three samples and no constant rows, the
centered matrix, its row-normalized version and the row Gram of the normalized version have equal
rank. -/
theorem centered_ranks {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G) :
    (centered G).rank = (standardized G).rank ∧
      (standardized G * (standardized G)ᵀ).rank = (standardized G).rank := by
  have h₁ : standardized G = diagonal (fun i => (length G i)⁻¹) * centered G := by
    ext i k
    simp [diagonal_mul, standardized, div_eq_inv_mul]
  have h₂ : centered G = diagonal (length G) * standardized G := by
    ext i k
    simp only [diagonal_mul, standardized, of_apply]
    field_simp [(length_pos h i).ne']
  exact ⟨le_antisymm ((congrArg Matrix.rank h₂).le.trans (rank_mul_le_right _ _))
    ((congrArg Matrix.rank h₁).le.trans (rank_mul_le_right _ _)), rank_self_mul_transpose _⟩

/-- For at least two raw rows, all nonconstant, with at least three samples and perfect absolute
Pearson correlation, the unit-centered matrix has top squared singular value `n` and no other
nonzero singular values. This conclusion concerns standardized data, not raw data. -/
theorem perfect_spectrum {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (hp : ∀ i j, |empiricalPearson G i j| = 1) :
    let s := (toEuclideanLin (standardized G)).singularValues
    s 0 ^ 2 = n ∧ ∀ k, 1 ≤ k → s k = 0 := by
  have he := (cci_eq_one_iff_perfect h).mpr hp
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.two_rows; omega)
  refine ⟨(div_eq_one_iff_eq hn).mp he, fun k hk => ?_⟩
  apply ((toEuclideanLin (standardized G)).singularValues_eq_zero_iff_le_finrank_range).mpr
  rwa [rank_range, (cci_eq_one_iff_rank h).mp he]

end MathlibExt.Probability.Statistics.CentralizedConcordance
