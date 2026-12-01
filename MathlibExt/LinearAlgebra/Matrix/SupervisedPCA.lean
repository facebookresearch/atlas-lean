/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.LinearAlgebra.Matrix.Centering

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order

/-!
# Supervised principal component analysis

For feature-by-observation data `X` and a symmetric response matrix `L`, the signed trace score
of a projected linear kernel is the normalized trace of a compression of `X H L H Xᵀ`. The
leading eigenframe attains its maximum by the Ky Fan principle. When `2 ≤ n` and `L` is a
positive semidefinite Gram matrix, this score is nonnegative empirical HSIC. Symmetry alone
suffices for the optimization, but not for that statistical interpretation.

* E. Barshan et al., *Supervised principal component analysis: visualization, classification and
  regression on subspaces and submanifolds*, doi:10.1016/j.patcog.2010.12.015.
* Y. Hao et al., *Integrated analysis of multimodal single-cell data*, STAR Methods,
  doi:10.1016/j.cell.2021.04.048 (PMC8238499).
-/

@[expose] public section

namespace Matrix.SupervisedPCA

open scoped InnerProductSpace

variable {n p d : ℕ}

/-- The centering matrix `I - (1/n) e eᵀ`, where every coordinate of `e` is one. -/
noncomputable abbrev centering (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.centering (Fin n)

@[simp] theorem transpose_centering (n : ℕ) : (centering n)ᵀ = centering n :=
  Matrix.transpose_centering (Fin n)

/-- For `2 ≤ n` and positive semidefinite Gram matrices `K` and `L`, this is the nonnegative
empirical Hilbert–Schmidt independence criterion. If `K` is a Gram matrix but `L` is only
symmetric, the same trace defines a signed score, not necessarily a measure of dependence.
For `n = 1` inverse zero is zero; for `n = 0` the trace is empty. -/
noncomputable def hsic (K L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / ((n : ℝ) - 1) ^ 2) * (K * centering n * L * centering n).trace

/-- The linear Gram matrix of the observations after projection onto the columns of `U`. -/
noncomputable def linearKernel (X : Matrix (Fin p) (Fin n) ℝ) (U : Matrix (Fin p) (Fin d) ℝ) :=
  (Uᵀ * X)ᵀ * (Uᵀ * X)

theorem linearKernel_eq (X : Matrix (Fin p) (Fin n) ℝ) (U : Matrix (Fin p) (Fin d) ℝ) :
    linearKernel X U = Xᵀ * U * Uᵀ * X := by simp [linearKernel, Matrix.mul_assoc]

/-- The feature matrix `X H L H Xᵀ`. For symmetric `L` its leading eigenvectors give
supervised loadings; the formula itself also accepts nonsymmetric matrices. -/
noncomputable def featureMatrix (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :=
  X * centering n * L * centering n * Xᵀ

/-- Moving the factors around the trace reduces the projected signed trace score to a compression
in feature space. This algebraic identity does not assume symmetry or orthonormality. -/
theorem hsic_linearKernel (X : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin p) (Fin d) ℝ) :
    hsic (linearKernel X U) L = (1 / ((n : ℝ) - 1) ^ 2) * (Uᵀ * featureMatrix X L * U).trace := by
  unfold hsic
  rw [linearKernel_eq]
  congr 1
  calc _ = ((Xᵀ * U) * (Uᵀ * X * centering n * L * centering n)).trace := by
            simp only [Matrix.mul_assoc]
       _ = _ := by rw [trace_mul_comm]; simp only [featureMatrix, Matrix.mul_assoc]

private theorem featureMatrix_congruence (X : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    featureMatrix X L = (X * centering n) * L * (X * centering n)ᴴ := by
  simp [featureMatrix, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

theorem featureMatrix_isHermitian (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) : (featureMatrix X L).IsHermitian := by
  rw [featureMatrix_congruence]
  exact isHermitian_mul_mul_conjTranspose _ hL

theorem featureMatrix_posSemidef (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.PosSemidef) : (featureMatrix X L).PosSemidef := by
  rw [featureMatrix_congruence]
  exact hL.mul_mul_conjTranspose_same _

open scoped MatrixOrder in
/-- Empirical HSIC is nonnegative when both arguments are positive semidefinite Gram matrices.
The inequality also holds for the totalized values at zero and one observations. -/
theorem hsic_nonneg {K L : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hL : L.PosSemidef) :
    0 ≤ hsic K L := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  have hk : K = linearKernel A (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [linearKernel, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hA
  rw [hk, hsic_linearKernel, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact mul_nonneg (by positivity) (featureMatrix_posSemidef A hL).trace_nonneg

/-- Right multiplication by `H` subtracts the mean of each feature from every observation. -/
theorem mul_centering_apply (X : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    (X * centering n) i j = X i j - (∑ k, X i k) / n := by
  rw [Matrix.mul_apply]
  simp [centering, Matrix.centering, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply,
    div_eq_mul_inv, Finset.sum_mul]

/-- With identity supervision the feature matrix is the centered scatter matrix, hence `(n - 1)`
times the unbiased sample covariance for `2 ≤ n`. Observations here index columns, not rows. -/
theorem featureMatrix_one_apply (X : Matrix (Fin p) (Fin n) ℝ) (i j : Fin p) :
    featureMatrix X 1 i j = ∑ k, (X i k - (∑ l, X i l) / n) * (X j k - (∑ l, X j l) / n) := by
  rw [featureMatrix_congruence, Matrix.mul_one, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply]
  simp only [transpose_apply, mul_centering_apply]

section Spectrum

variable {Q : Matrix (Fin p) (Fin p) ℝ}

local notation:max "spec " h:arg => LinearMap.IsSymmetric.eigenvalues
  (isSymmetric_toEuclideanLin_iff.mpr h) finrank_euclideanSpace_fin
local notation:max "axes " h:arg => LinearMap.IsSymmetric.eigenvectorBasis
  (isSymmetric_toEuclideanLin_iff.mpr h) finrank_euclideanSpace_fin

/-- The first `d` columns of an orthonormal eigenbasis, in nonincreasing eigenvalue order. -/
noncomputable def leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) : Matrix (Fin p) (Fin d) ℝ :=
  of fun i j ↦ (axes hQ (j.castLE hd)) i

private theorem fullFrame_mem (hQ : Q.IsHermitian) :
    leadingFrame hQ (le_refl p) ∈ unitaryGroup (Fin p) ℝ :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toMatrix_orthonormalBasis_mem_unitary (axes hQ)

/-- The selected eigenvectors have identity Gram matrix, including for the empty frame. -/
theorem leadingFrame_orthonormal (hQ : Q.IsHermitian) (hd : d ≤ p) :
    (leadingFrame hQ hd)ᵀ * leadingFrame hQ hd = 1 := by
  have full := mem_unitaryGroup_iff'.mp (fullFrame_mem hQ)
  change (leadingFrame hQ (le_refl p))ᴴ * _ = _ at full
  rw [conjTranspose_eq_transpose_of_trivial] at full
  rw [← submatrix_one (Fin.castLE hd) (Fin.castLE_injective hd), ← full,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

/-- Column `j` of the selected frame is an eigenvector for the `j`-th largest eigenvalue. -/
theorem mul_leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) :
    Q * leadingFrame hQ hd = leadingFrame hQ hd * diagonal (fun j ↦ spec hQ (j.castLE hd)) := by
  ext i j
  have hj := (isSymmetric_toEuclideanLin_iff.mpr hQ).apply_eigenvectorBasis
    finrank_euclideanSpace_fin (j.castLE hd)
  have hij := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hj
  rw [mul_diagonal, mul_comm]
  exact hij

/-- The compression to the leading eigenvectors attains the top eigenvalue sum. -/
theorem trace_leadingFrame (hQ : Q.IsHermitian) (hd : d ≤ p) :
    ((leadingFrame hQ hd)ᵀ * Q * leadingFrame hQ hd).trace =
      ∑ j : Fin d, spec hQ (j.castLE hd) := by
  rw [Matrix.mul_assoc, mul_leadingFrame, ← Matrix.mul_assoc, leadingFrame_orthonormal,
    one_mul, trace_diagonal]

-- In eigenbasis coordinates, the compression is diagonal-weighted. The row masses are
-- diagonal entries of an orthogonal projection: each is in [0,1] and their sum is d.
private theorem fullFrame_mul_transpose (hQ : Q.IsHermitian) :
    leadingFrame hQ (le_refl p) * (leadingFrame hQ (le_refl p))ᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp (fullFrame_mem hQ)

private theorem trace_in_frame (hQ : Q.IsHermitian) (U : Matrix (Fin p) (Fin d) ℝ) :
    let W := (leadingFrame hQ (le_refl p))ᵀ * U
    (Uᵀ * Q * U).trace = ∑ i, spec hQ i * (W * Wᵀ) i i := by
  let V := leadingFrame hQ (le_refl p)
  let W := Vᵀ * U
  have hu : V * W = U := by
    rw [← Matrix.mul_assoc, fullFrame_mul_transpose, Matrix.one_mul]
  have hq : Vᵀ * Q * V = diagonal (spec hQ) := by
    rw [Matrix.mul_assoc, mul_leadingFrame, ← Matrix.mul_assoc, leadingFrame_orthonormal,
      Matrix.one_mul]
    rfl
  change _ = ∑ i, spec hQ i * (W * Wᵀ) i i
  calc _ = (Wᵀ * (Vᵀ * Q * V) * W).trace := by
            conv_lhs => rw [← hu, transpose_mul]
            simp only [Matrix.mul_assoc]
       _ = _ := by
            rw [hq, trace_mul_cycle]
            simp [trace, diag, mul_diagonal, mul_comm]

private theorem row_mass_bounds (W : Matrix (Fin p) (Fin d) ℝ) (h : Wᵀ * W = 1) (i : Fin p) :
    0 ≤ (W * Wᵀ) i i ∧ (W * Wᵀ) i i ≤ 1 := by
  let P := W * Wᵀ
  have ht : Pᵀ = P := by simp [P]
  have hp : P * P = P := by
    simp only [P, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W Wᵀ, h, Matrix.one_mul]
  have hh := (posSemidef_self_mul_conjTranspose W).diag_nonneg (i := i)
  have hc := (posSemidef_self_mul_conjTranspose (1 - P)).diag_nonneg (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, ht,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp, sub_self, sub_zero] at hc
  exact ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using hh,
    sub_nonneg.mp (by simpa [sub_apply] using hc)⟩

private theorem sum_row_mass (W : Matrix (Fin p) (Fin d) ℝ) (h : Wᵀ * W = 1) :
    ∑ i, (W * Wᵀ) i i = (d : ℝ) := by
  change (W * Wᵀ).trace = _
  rw [trace_mul_comm, h, trace_one]
  simp

-- Extend a sum over the first d indices by zero, without choosing an inhabitant of Fin d.
private theorem prefix_sum {M : Type*} [AddCommMonoid M] (hd : d ≤ p) (f : Fin p → M) :
    (∑ i : Fin p, if i.val < d then f i else 0) = ∑ j : Fin d, f (j.castLE hd) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (j : Fin d) _ ↦ j.castLE hd)
  · exact fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · exact fun _ _ _ _ h ↦ Fin.castLE_injective hd h
  · exact fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

private theorem shifted_mass_le (s w : Fin p → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (c : ℝ) (hc₁ : ∀ i : Fin p, i.val < d → c ≤ s i) (hc₂ : ∀ i : Fin p, d ≤ i.val → s i ≤ c)
    (i : Fin p) :
    (s i - c) * w i ≤ (if i.val < d then s i - c else 0) := by
  split_ifs with hi
  · exact mul_le_of_le_one_right (sub_nonneg.mpr (hc₁ i hi)) (hw i).2
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc₂ i (not_lt.mp hi))) (hw i).1

private theorem shifted_mass_sum (s w : Fin p → ℝ) (hd : d ≤ p) (hsum : ∑ i, w i = d) (c : ℝ) :
    (∑ i : Fin p, ((if i.val < d then s i - c else 0) - (s i - c) * w i)) =
      (∑ j : Fin d, s (j.castLE hd)) - ∑ i, s i * w i := by
  simp only [Finset.sum_sub_distrib, prefix_sum hd, sub_mul, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem eigenCoords_orthonormal (hQ : Q.IsHermitian) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) :
    let W := (leadingFrame hQ (le_refl p))ᵀ * U
    Wᵀ * W = 1 := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (leadingFrame hQ (le_refl p)), fullFrame_mul_transpose, Matrix.one_mul, hU]

/-- **Ky Fan maximum principle (upper bound).** The trace on any orthonormal `d`-frame is at
most the sum of the `d` largest eigenvalues, counted with multiplicity. No positivity is needed. -/
theorem trace_le_sum_eigenvalues (hQ : Q.IsHermitian) (hd : d ≤ p) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : (Uᵀ * Q * U).trace ≤ ∑ j : Fin d, spec hQ (j.castLE hd) := by
  let W := (leadingFrame hQ (le_refl p))ᵀ * U
  let w := fun i ↦ (W * Wᵀ) i i
  have hW : Wᵀ * W = 1 := eigenCoords_orthonormal hQ hU
  rw [trace_in_frame hQ U]
  change (∑ i, spec hQ i * w i) ≤ _
  obtain rfl | hp := Nat.eq_zero_or_pos p
  · have : d = 0 := by omega
    subst d
    simp
  let k : Fin p := ⟨min d (p - 1), by omega⟩
  have hs := (isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone finrank_euclideanSpace_fin
  have h := shifted_mass_le (spec hQ) w (row_mass_bounds W hW) (spec hQ k) (d := d)
    (fun i hi ↦ hs (show i ≤ k from (by change i.val ≤ min d (p - 1); omega)))
    (fun i hi ↦ hs (show k ≤ i from (by change min d (p - 1) ≤ i.val; omega)))
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sub_nonneg.mpr (h i))
  rwa [shifted_mass_sum _ _ hd (sum_row_mass W hW), sub_nonneg] at hn

private theorem tail_zero_of_optimal (s w : Fin p → ℝ) (hs : Antitone s) (hd₀ : 0 < d)
    (hdp : d < p) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i, w i = d)
    (hgap : s ⟨d, hdp⟩ < s ⟨d - 1, by omega⟩)
    (heq : ∑ i, s i * w i = ∑ j : Fin d, s (j.castLE hdp.le)) :
    ∀ i : Fin p, d ≤ i.val → w i = 0 := by
  let k : Fin p := ⟨d - 1, by omega⟩
  have hi₁ (i : Fin p) (hi : i.val < d) : s k ≤ s i := hs (by change i.val ≤ d - 1; omega)
  have hi₂ (i : Fin p) (hi : d ≤ i.val) : s i < s k := (hs (show (⟨d, hdp⟩ : Fin p) ≤ i
    from hi)).trans_lt hgap
  have hn := shifted_mass_le s w hw (s k) hi₁ (fun i hi ↦ (hi₂ i hi).le)
  have hz := shifted_mass_sum s w hdp.le hsum (s k)
  rw [heq, sub_self] at hz
  intro i hi
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hn j))).mp hz i
    (Finset.mem_univ _)
  rw [ite_eq_right (not_lt.mpr hi), zero_sub, neg_eq_zero, mul_eq_zero] at hz'
  exact hz'.resolve_left (sub_ne_zero.mpr (hi₂ i hi).ne)

/-- With a strict gap across the cutoff, every maximizing frame is the leading eigenframe times
an orthogonal change of coordinates. There is no claim that individual eigenvectors are unique. -/
theorem eq_leadingFrame_mul_of_gap (hQ : Q.IsHermitian) (hd₀ : 0 < d) (hdp : d < p)
    (hgap : spec hQ ⟨d, hdp⟩ < spec hQ ⟨d - 1, by omega⟩) {U : Matrix (Fin p) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (heq : (Uᵀ * Q * U).trace = ∑ j : Fin d, spec hQ (j.castLE hdp.le)) :
    ∃ R : orthogonalGroup (Fin d) ℝ, U = leadingFrame hQ hdp.le * R.val := by
  let V := leadingFrame hQ (le_refl p)
  let W := Vᵀ * U
  have hW : Wᵀ * W = 1 := eigenCoords_orthonormal hQ hU
  have hVW : V * W = U := by
    rw [← Matrix.mul_assoc, fullFrame_mul_transpose, Matrix.one_mul]
  rw [trace_in_frame hQ] at heq
  have hz := tail_zero_of_optimal (spec hQ) (fun i ↦ (W * Wᵀ) i i)
    ((isSymmetric_toEuclideanLin_iff.mpr hQ).eigenvalues_antitone _) hd₀ hdp
    (row_mass_bounds W hW) (sum_row_mass W hW) hgap heq
  have hzero (i : Fin p) (hi : d ≤ i.val) (j : Fin d) : W i j = 0 := by
    have h := hz i hi
    simp only [Matrix.mul_apply, transpose_apply, ← sq] at h
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ sq_nonneg (W i a))).mp h j (Finset.mem_univ _))
  let R := W.submatrix (Fin.castLE hdp.le) id
  have hUR : U = leadingFrame hQ hdp.le * R := by
    rw [← hVW]
    ext i j
    change ∑ k, V i k * W k j = ∑ k : Fin d, V i (k.castLE hdp.le) * W (k.castLE hdp.le) j
    rw [← prefix_sum hdp.le (fun k ↦ V i k * W k j)]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · rw [hzero k (not_lt.mp hk), mul_zero]
  refine ⟨⟨R, (mem_orthogonalGroup_iff' _ _).mpr ?_⟩, hUR⟩
  rw [hUR, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leadingFrame hQ hdp.le)ᵀ,
    leadingFrame_orthonormal, Matrix.one_mul] at hU
  exact hU

/-- Every ordered feature eigenvalue is nonnegative for a positive semidefinite response kernel. -/
theorem featureMatrix_eigenvalue_nonneg (X : Matrix (Fin p) (Fin n) ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.PosSemidef) (i : Fin p) :
    0 ≤ spec (featureMatrix_isHermitian X hL.isHermitian) i :=
  (isPositive_toEuclideanLin_iff.mpr (featureMatrix_posSemidef X hL)).nonneg_eigenvalues _ i

/-- At the leading eigenframe, the signed trace score equals the normalized sum of the leading
feature eigenvalues. This identity holds at every sample size with the totalized normalization;
it gives empirical HSIC when `2 ≤ n` and `L` is a positive semidefinite Gram matrix. -/
theorem hsic_leadingFrame (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hd : d ≤ p) :
    let hQ := featureMatrix_isHermitian X hL
    hsic (linearKernel X (leadingFrame hQ hd)) L =
      (1 / ((n : ℝ) - 1) ^ 2) * ∑ j : Fin d, spec hQ (j.castLE hd) := by
  intro hQ
  rw [hsic_linearKernel, trace_leadingFrame]

/-- With `2 ≤ n`, the leading eigenframe attains the sum of the leading feature eigenvalues
divided by `(n - 1)²`. For a positive semidefinite response Gram matrix `L` this is the maximum
of nonnegative empirical HSIC. For merely symmetric `L` it is the maximum of the signed trace
score; even this maximum can be negative. -/
theorem isGreatest_hsic (X : Matrix (Fin p) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hn : 2 ≤ n) (hd : d ≤ p) :
    IsGreatest {z : ℝ | ∃ U : Matrix (Fin p) (Fin d) ℝ, Uᵀ * U = 1 ∧ hsic (linearKernel X U) L = z}
      ((1 / ((n : ℝ) - 1) ^ 2) *
        ∑ j : Fin d, spec (featureMatrix_isHermitian X hL) (j.castLE hd)) := by
  let hQ := featureMatrix_isHermitian X hL
  refine ⟨⟨leadingFrame hQ hd, leadingFrame_orthonormal hQ hd, hsic_leadingFrame X hL hd⟩, ?_⟩
  rintro z ⟨U, hU, rfl⟩
  rw [hsic_linearKernel]
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  exact mul_le_mul_of_nonneg_left (trace_le_sum_eigenvalues hQ hd hU)
    (one_div_pos.mpr (sq_pos_of_pos (sub_pos.mpr h))).le

end Spectrum

end Matrix.SupervisedPCA
