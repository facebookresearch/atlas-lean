/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt
import MathlibExt.Analysis.InnerProductSpace.WeylPerturbation
import MathlibExt.LinearAlgebra.Matrix.RealSVD

/-!
# Davis–Kahan bounds with a population eigengap

We use full, ordered orthogonal eigenframes to represent the two spectra with multiplicity.
The residual for the perturbed frame uses the **population** eigenvalues at the selected
positions. Weyl and Hoffman–Wielandt bound the cost of substituting these eigenvalues; the
complementary coordinates in the population eigenframe give the lower residual bound.

## References

* Y. Yu, T. Wang and R. J. Samworth, *A useful variant of the Davis–Kahan theorem for
  statisticians*, Biometrika 102 (2015), 315–323, DOI 10.1093/biomet/asv008. The residual
  and alignment arguments follow the proof of Theorem 2 in arXiv:1405.0680v1, pp. 8–9.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open WithLp

namespace Matrix

open MathlibExt.Analysis.InnerProductSpace.WeylPerturbationWanted
  (weyl_eigenvalue_perturbation_le)
open MathlibExt.Analysis.InnerProductSpace.HoffmanWielandtWanted
  (hoffman_wielandt_hermitian)

variable {m n k d : ℕ}

/-- The Frobenius norm of the diagonal matrix of sines of the principal angles for two
real `n × d` orthonormal column frames `X` and `Y`. The cosines are the first `d` singular
values of the Euclidean linear map represented by `Yᵀ * X`. The formula itself is defined
for all real `n × d` matrices. -/
noncomputable def sinPrincipalAnglesNorm (X Y : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ‖diagonal (fun j : Fin d ↦
    Real.sin (Real.arccos ((Yᵀ * X).toEuclideanLin.singularValues j.val)))‖

private theorem frob_sq (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  simp_rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem frob_sq_trace (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frob_sq, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem frob_sq_diagonal (a : Fin n → ℝ) :
    ‖diagonal a‖ ^ 2 = ∑ i, a i ^ 2 := by
  simp only [frobenius_norm_diagonal, EuclideanSpace.real_norm_sq_eq]

private theorem orthogonal_mul_transpose (Q : orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2

private theorem orthogonal_transpose_mul (Q : orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2

private theorem gram_mul (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by
  simp only [transpose_mul, Matrix.mul_assoc]

private theorem gram_sub (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A - B)ᵀ * (A - B) = Aᵀ * A - Aᵀ * B - Bᵀ * A + Bᵀ * B := by
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- **Isometric left multiplication preserves the Frobenius norm.** A real matrix with
orthonormal columns preserves the Frobenius norm of every matrix it multiplies on the left. -/
theorem frobenius_norm_mul_of_orthonormalCols (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) : ‖A * B‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [frob_sq_trace, gram_mul, hA, Matrix.mul_one]

private theorem frob_mul_right (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hB : B * Bᵀ = 1) : ‖A * B‖ = ‖A‖ := by
  have h : (Bᵀ)ᵀ * Bᵀ = 1 := by simpa only [transpose_transpose] using hB
  simpa only [← transpose_mul, frobenius_norm_transpose] using
    frobenius_norm_mul_of_orthonormalCols Bᵀ Aᵀ h

private theorem sum_sq_embedding_le (e : Fin d ↪ Fin n) (a : Fin n → ℝ) :
    (∑ j, a (e j) ^ 2) ≤ ∑ i, a i ^ 2 := calc
  _ = ∑ i ∈ (Finset.univ : Finset (Fin d)).map e, a i ^ 2 := by rw [Finset.sum_map]
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ sq_nonneg _)

private theorem gram_submatrix_cols (A : Matrix (Fin m) (Fin n) ℝ) (e : Fin d ↪ Fin n)
    (hA : Aᵀ * A = 1) : (A.submatrix id e)ᵀ * A.submatrix id e = 1 := by
  ext i j
  have h := congrFun (congrFun hA (e i)) (e j)
  have he : e i = e j ↔ i = j := e.injective.eq_iff
  simpa only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply, he]
    using h

private theorem mul_submatrix_cols (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (e : Fin d ↪ Fin k) : A * B.submatrix id e = (A * B).submatrix id e := by
  ext i j
  rfl

private theorem frob_submatrix_cols_le (A : Matrix (Fin m) (Fin n) ℝ) (e : Fin d ↪ Fin n) :
    ‖A.submatrix id e‖ ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq, frob_sq]
  exact Finset.sum_le_sum fun i _ ↦ sum_sq_embedding_le e (A i)

private theorem frob_mul_le_sqrt_card_opNorm
    (D : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin d) ℝ) (hY : Yᵀ * Y = 1) :
    ‖D * Y‖ ≤ Real.sqrt (d : ℝ) * ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
  let T := D.toEuclideanLin.toContinuousLinearMap
  let y (j : Fin d) : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i ↦ Y i j)
  have hy (j : Fin d) : ‖y j‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h := congrFun (congrFun hY j) j
    rw [one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa only [y, PiLp.toLp_apply, Matrix.mul_apply, transpose_apply,
      Matrix.one_apply_eq, pow_two] using h
  have hcol (j : Fin d) : (∑ i, (D * Y) i j ^ 2) = ‖T (y j)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  change ‖D * Y‖ ≤ Real.sqrt (d : ℝ) * ‖T‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), frob_sq, Finset.sum_comm]
  simp_rw [hcol]
  calc
    (∑ j, ‖T (y j)‖ ^ 2) ≤ ∑ _j : Fin d, ‖T‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [hy j, mul_one] using T.le_opNorm (y j)
    _ = _ := by simp [nsmul_eq_mul]

private theorem charpoly_euclideanLin {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) : A.toEuclideanLin.charpoly = A.charpoly := by
  rw [← A.toEuclideanLin.charpoly_toMatrix (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private theorem charpoly_eq_of_eigenframe {𝕜 : Type*} [RCLike 𝕜]
    (A D U Z : Matrix (Fin n) (Fin n) 𝕜) (hUZ : U * Z = 1) (hZU : Z * U = 1)
    (hAU : A * U = U * D) : A.charpoly = D.charpoly := by
  have hA : A = U * (D * Z) := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M * Z) hAU
    simpa only [Matrix.mul_assoc, hUZ, Matrix.mul_one] using h
  calc
    A.charpoly = (U * (D * Z)).charpoly := congrArg Matrix.charpoly hA
    _ = (D * Z * U).charpoly := Matrix.charpoly_mul_comm _ _
    _ = D.charpoly := by rw [Matrix.mul_assoc, hZU, Matrix.mul_one]

private theorem eigenvalues_of_diagonal_charpoly {𝕜 : Type*} [RCLike 𝕜]
    {T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)} (hT : T.IsSymmetric)
    (a : Fin n → ℝ) (ha : Antitone a)
    (hchar : T.charpoly = (diagonal (fun i ↦ (a i : 𝕜))).charpoly) :
    hT.eigenvalues finrank_euclideanSpace_fin = a := by
  classical
  have hr : T.charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ a) (Finset.univ : Finset (Fin n)).val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [← List.ofFn_inj, ← hT.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin]
  simp_rw [hr, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact ha.sortedGE_ofFn

private def complexify (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofReal

private theorem complexify_mul (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  ext i j
  simp only [complexify, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem complexify_sub (A B : Matrix (Fin m) (Fin n) ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp only [complexify, Matrix.map_apply, Matrix.sub_apply, Complex.ofReal_sub]

private theorem complexify_one : complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [complexify, Matrix.one_apply, hij]

private theorem complexify_diagonal (a : Fin n → ℝ) :
    complexify (diagonal a) = diagonal (fun i ↦ (a i : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [complexify, hij]

private theorem hermitian_complexify {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (complexify A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have h : A j i = A i j := by simpa using hA.apply i j
  simpa only [complexify, Matrix.map_apply, ← starRingEnd_apply, Complex.conj_ofReal]
    using congrArg Complex.ofReal h

private theorem complexify_eigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (U : orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) (ha : Antitone a)
    (hAU : A * (U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal a) :
    (isSymmetric_toEuclideanLin_iff.mpr (hermitian_complexify hA)).eigenvalues
      finrank_euclideanSpace_fin = a := by
  let u : Matrix (Fin n) (Fin n) ℝ := U
  have h1 : complexify u * complexify uᵀ = 1 := by
    simpa only [complexify_mul, complexify_one] using
      congrArg complexify (orthogonal_mul_transpose U)
  have h2 : complexify uᵀ * complexify u = 1 := by
    simpa only [complexify_mul, complexify_one] using
      congrArg complexify (orthogonal_transpose_mul U)
  have h3 : complexify A * complexify u = complexify u * diagonal (fun i ↦ (a i : ℂ)) := by
    simpa only [complexify_mul, complexify_diagonal] using congrArg complexify hAU
  apply eigenvalues_of_diagonal_charpoly _ a ha
  rw [charpoly_euclideanLin]
  exact charpoly_eq_of_eigenframe _ _ _ _ h1 h2 h3

-- Only this direction is needed to transfer Weyl's estimate to the real operator norm.
private theorem complexify_opNorm_le (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖(complexify D).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖D.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  let T := (complexify D).toEuclideanLin.toContinuousLinearMap
  let S := D.toEuclideanLin.toContinuousLinearMap
  change ‖T‖ ≤ ‖S‖
  apply ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S)
  intro z
  let x : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i ↦ (z i).re)
  let y : EuclideanSpace ℝ (Fin n) := toLp 2 (fun i ↦ (z i).im)
  have hsum (f : Fin n → ℂ) (s : Finset (Fin n)) :
      (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re ∧
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert, hi, Complex.add_re, Complex.add_im, ih.1, ih.2]
  have hre (i : Fin n) : (T z i).re = S x i := by
    change (∑ j, (D i j : ℂ) * z j).re = ∑ j, D i j * (z j).re
    rw [(hsum _ _).1]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him (i : Fin n) : (T z i).im = S y i := by
    change (∑ j, (D i j : ℂ) * z j).im = ∑ j, D i j * (z j).im
    rw [(hsum _ _).2]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsq (w : EuclideanSpace ℂ (Fin n)) :
      ‖w‖ ^ 2 = (∑ i, (w i).re ^ 2) + ∑ i, (w i).im ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, x, y, PiLp.toLp_apply] using hsq z
  have hTz : ‖T z‖ ^ 2 = ‖S x‖ ^ 2 + ‖S y‖ ^ 2 := by
    simpa only [hre, him, EuclideanSpace.real_norm_sq_eq] using hsq (T z)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hTz, mul_pow, hz, mul_add]
  simpa only [mul_pow] using
    add_le_add (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm x) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm y) 2)

private theorem euclideanLin_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  apply LinearMap.ext
  intro x
  apply WithLp.ofLp_injective 2
  simp only [toLpLin_apply, LinearMap.comp_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

private theorem euclideanLin_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_conjTranspose]

-- The rectangular SVD returns ordered nonnegative coefficients. Identify them with Mathlib's
-- singular values by applying sorted characteristic roots to the Gram matrix.
private theorem square_svd (W : Matrix (Fin d) (Fin d) ℝ) :
    ∃ P Q : orthogonalGroup (Fin d) ℝ,
      W * (Q : Matrix (Fin d) (Fin d) ℝ) = (P : Matrix (Fin d) (Fin d) ℝ) *
        diagonal (fun i : Fin d ↦ W.toEuclideanLin.singularValues i.val) := by
  obtain ⟨P, Q, a, ha, haOrder, _, hW⟩ := exists_orthogonalGroup_mul_eq_rectangularDiagonal d d W
  let p : Matrix (Fin d) (Fin d) ℝ := P
  let q : Matrix (Fin d) (Fin d) ℝ := Q
  have hdiag : Matrix.of (fun i j : Fin d ↦ if i.val = j.val then a j else 0) = diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  rw [hdiag] at hW
  change W * q = p * diagonal a at hW
  have hG : qᵀ * (Wᵀ * W) * q = diagonal (fun i ↦ a i ^ 2) := calc
    _ = (W * q)ᵀ * (W * q) := (gram_mul W q).symm
    _ = (p * diagonal a)ᵀ * (p * diagonal a) := by rw [hW]
    _ = _ := by
      rw [gram_mul, orthogonal_transpose_mul P, Matrix.mul_one, Matrix.diagonal_transpose]
      ext i j
      by_cases hij : i = j <;> simp [hij, pow_two]
  let T := W.toEuclideanLin
  have hT : (Wᵀ * W).toEuclideanLin = T.adjoint ∘ₗ T := by
    change _ = W.toEuclideanLin.adjoint ∘ₗ W.toEuclideanLin
    rw [euclideanLin_mul, euclideanLin_transpose]
  have hc : (T.adjoint ∘ₗ T).charpoly = (diagonal (fun i ↦ a i ^ 2)).charpoly := calc
    _ = (Wᵀ * W).charpoly := by rw [← hT, charpoly_euclideanLin]
    _ = (qᵀ * (Wᵀ * W) * q).charpoly := by
      rw [Matrix.charpoly_mul_comm (qᵀ * (Wᵀ * W)) q, ← Matrix.mul_assoc q qᵀ,
        orthogonal_mul_transpose Q, Matrix.one_mul]
    _ = _ := by rw [hG]
  have he := eigenvalues_of_diagonal_charpoly T.isSymmetric_adjoint_comp_self
    (fun i ↦ a i ^ 2) (fun _ j hij ↦ pow_le_pow_left₀ (ha j) (haOrder hij) 2) hc
  have hs (i : Fin d) : T.singularValues i.val = a i := by
    apply (sq_eq_sq₀ (T.singularValues_nonneg _) (ha i)).mp
    exact (T.sq_singularValues_fin finrank_euclideanSpace_fin i).trans (congrFun he i)
  refine ⟨P, Q, ?_⟩
  change W * q = p * diagonal (fun i : Fin d ↦ T.singularValues i.val)
  simpa only [hs] using hW

private theorem principalAngles_alignment (X Y : Matrix (Fin n) (Fin d) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) :
    sinPrincipalAnglesNorm X Y ^ 2 = (d : ℝ) - ‖Yᵀ * X‖ ^ 2 ∧
    ∃ O : orthogonalGroup (Fin d) ℝ,
      ‖Y * (O : Matrix (Fin d) (Fin d) ℝ) - X‖ ≤ Real.sqrt 2 * sinPrincipalAnglesNorm X Y := by
  let W := Yᵀ * X
  let σ (i : Fin d) := W.toEuclideanLin.singularValues i.val
  let D := diagonal σ
  obtain ⟨P, Q, hS⟩ := square_svd W
  let p : Matrix (Fin d) (Fin d) ℝ := P
  let q : Matrix (Fin d) (Fin d) ℝ := Q
  change W * q = p * D at hS
  let L := Y * p
  let R := X * q
  have hL : Lᵀ * L = 1 := by
    change (Y * p)ᵀ * (Y * p) = _
    rw [gram_mul, hY, Matrix.mul_one, orthogonal_transpose_mul P]
  have hR : Rᵀ * R = 1 := by
    change (X * q)ᵀ * (X * q) = _
    rw [gram_mul, hX, Matrix.mul_one, orthogonal_transpose_mul Q]
  have hLR : Lᵀ * R = D := calc
    _ = pᵀ * (W * q) := by simp only [L, R, W, transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hS, ← Matrix.mul_assoc, orthogonal_transpose_mul P, Matrix.one_mul]
  have hRL : Rᵀ * L = D := by
    simpa only [transpose_mul, transpose_transpose, D, diagonal_transpose] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Mᵀ) hLR
  have hG : (L - R)ᵀ * (L - R) = 1 - D - D + 1 := by
    rw [gram_sub, hL, hR, hLR, hRL]
  have hσ₀ (i : Fin d) : 0 ≤ σ i := W.toEuclideanLin.singularValues_nonneg i.val
  have hσ₁ (i : Fin d) : σ i ≤ 1 := by
    have h : 0 ≤ ((L - R)ᵀ * (L - R)) i i := by
      simp only [Matrix.mul_apply, transpose_apply, ← pow_two]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hG] at h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, D, diagonal_apply_eq] at h
    linarith
  have hsin : sinPrincipalAnglesNorm X Y ^ 2 = ∑ i, (1 - σ i ^ 2) := by
    change ‖diagonal (fun i ↦ Real.sin (Real.arccos (σ i)))‖ ^ 2 = _
    rw [frob_sq_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := pow_le_pow_left₀ (hσ₀ i) (hσ₁ i) 2
    rw [Real.sin_arccos, Real.sq_sqrt]
    exact sub_nonneg.mpr (by simpa only [one_pow] using h)
  have hW : ‖W‖ ^ 2 = ∑ i, σ i ^ 2 := calc
    _ = ‖W * q‖ ^ 2 := by rw [frob_mul_right W q (orthogonal_mul_transpose Q)]
    _ = ‖D‖ ^ 2 := by
      rw [hS, frobenius_norm_mul_of_orthonormalCols p D (orthogonal_transpose_mul P)]
    _ = _ := frob_sq_diagonal σ
  constructor
  · change sinPrincipalAnglesNorm X Y ^ 2 = (d : ℝ) - ‖W‖ ^ 2
    rw [hsin, hW, Finset.sum_sub_distrib]
    simp
  · let O : Matrix (Fin d) (Fin d) ℝ := p * qᵀ
    have hO : O ∈ orthogonalGroup (Fin d) ℝ := by
      apply (mem_orthogonalGroup_iff (Fin d) ℝ).mpr
      calc
        O * Oᵀ = p * ((qᵀ * q) * pᵀ) := by
          simp only [O, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [orthogonal_transpose_mul Q, Matrix.one_mul, orthogonal_mul_transpose P]
    refine ⟨⟨O, hO⟩, ?_⟩
    change ‖Y * O - X‖ ≤ _
    have hrotate : (Y * O - X) * q = L - R := by
      have h : (Y * O) * q = L := by
        change (Y * (p * qᵀ)) * q = Y * p
        simp only [Matrix.mul_assoc]
        rw [orthogonal_transpose_mul Q, Matrix.mul_one]
      rw [Matrix.sub_mul, h]
    have halign : ‖Y * O - X‖ = ‖L - R‖ := by
      rw [← hrotate, frob_mul_right _ q (orthogonal_mul_transpose Q)]
    have hdist : ‖L - R‖ ^ 2 = ∑ i, 2 * (1 - σ i) := by
      rw [frob_sq_trace, hG]
      change (∑ i, (1 - D - D + 1) i i) = _
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, D, diagonal_apply_eq]
      ring
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [halign, hdist, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change _ ≤ 2 * sinPrincipalAnglesNorm X Y ^ 2
    rw [hsin, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := mul_nonneg (hσ₀ i) (sub_nonneg.mpr (hσ₁ i))
    nlinarith only [h]

/-- **Squared principal sines in complementary coordinates.** For an orthonormal frame $Y$
and selected columns of an orthogonal matrix $P$, the squared Frobenius sine norm equals
the sum of squared coordinates of $P^{\mathsf T}Y$ in the unselected rows. -/
theorem sinPrincipalAnglesNorm_sq_eq_sum_compl (P : orthogonalGroup (Fin n) ℝ)
    (e : Fin d ↪ Fin n) (Y : Matrix (Fin n) (Fin d) ℝ) (hY : Yᵀ * Y = 1) :
    let p : Matrix (Fin n) (Fin n) ℝ := P
    sinPrincipalAnglesNorm (p.submatrix id e) Y ^ 2 =
      ∑ i ∈ (Finset.univ.map e)ᶜ, ∑ j, ((pᵀ * Y) i j) ^ 2 := by
  classical
  intro p
  let X := p.submatrix id e
  let C := pᵀ * Y
  let I := Finset.univ.map e
  have hX := gram_submatrix_cols p e (orthogonal_transpose_mul P)
  have hsinSq := (principalAngles_alignment X Y hX hY).1
  have hinside : (∑ i ∈ I, ∑ j, C i j ^ 2) = ‖Yᵀ * X‖ ^ 2 := calc
    _ = ∑ i : Fin d, ∑ j, C (e i) j ^ 2 := by rw [Finset.sum_map]
    _ = ‖(Yᵀ * X)ᵀ‖ ^ 2 := by rw [frob_sq, transpose_mul, transpose_transpose]; rfl
    _ = _ := by rw [frobenius_norm_transpose]
  have hC : ‖C‖ ^ 2 = (d : ℝ) := by
    change ‖pᵀ * Y‖ ^ 2 = _
    have hpp : (pᵀ)ᵀ * pᵀ = 1 := by
      simpa only [transpose_transpose] using orthogonal_mul_transpose P
    rw [frobenius_norm_mul_of_orthonormalCols _ Y hpp, frob_sq_trace, hY, trace_one,
      Fintype.card_fin]
  rw [hsinSq]
  have h := Finset.sum_compl_add_sum I (fun i ↦ ∑ j, C i j ^ 2)
  rw [hinside, ← frob_sq, hC] at h
  linarith

/-- **Davis–Kahan with a population eigengap.** Let `A` and `B` be real symmetric `n × n`
matrices. The orthogonal matrices `P` and `Q` are full eigenframes, with eigenvalues `λ` and
`μ` in nonincreasing order, counted with multiplicity. The embedding `e : Fin d ↪ Fin n`
selects the same positions in both spectra, in particular allowing any matched contiguous
block. Write `X` and `Y` for the selected columns of `P` and `Q`. Assume `δ > 0` and that every
selected eigenvalue of `A` differs in absolute value by at least `δ` from every unselected
eigenvalue of `A`. When the block is the whole space this separation condition is vacuous.
No gap or small-perturbation condition is imposed on `B`.

Write `b` for the smaller of `sqrt d` times the Euclidean operator norm of `B - A` and the
Frobenius norm of `B - A`. Then the Frobenius norm of the sines of the principal angles,
computed from the singular values of `Yᵀ * X`, is at most `2 * b / δ`. Also there is an
orthogonal `d × d` matrix `O` with Frobenius distance `‖Y * O - X‖ ≤ 2 * sqrt 2 * b / δ`.
The argument follows Yu, Wang and Samworth, arXiv:1405.0680v1, Theorem 2. -/
theorem davisKahan_sinTheta (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (P Q : orthogonalGroup (Fin n) ℝ)
    (lam μ : Fin n → ℝ) (hlam : Antitone lam) (hμ : Antitone μ)
    (hP : A * (P : Matrix (Fin n) (Fin n) ℝ) = (P : Matrix (Fin n) (Fin n) ℝ) * diagonal lam)
    (hQ : B * (Q : Matrix (Fin n) (Fin n) ℝ) = (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal μ)
    (e : Fin d ↪ Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ∉ Set.range e → ∀ j : Fin d, δ ≤ |lam (e j) - lam i|) :
    let X := (P : Matrix (Fin n) (Fin n) ℝ).submatrix id e
    let Y := (Q : Matrix (Fin n) (Fin n) ℝ).submatrix id e
    let b := min (Real.sqrt (d : ℝ) * ‖(B - A).toEuclideanLin.toContinuousLinearMap‖) ‖B - A‖
    sinPrincipalAnglesNorm X Y ≤ 2 * b / δ ∧
      ∃ O : orthogonalGroup (Fin d) ℝ,
        ‖Y * (O : Matrix (Fin d) (Fin d) ℝ) - X‖ ≤ 2 * Real.sqrt 2 * b / δ := by
  classical
  intro X Y b
  let p : Matrix (Fin n) (Fin n) ℝ := P
  let q : Matrix (Fin n) (Fin n) ℝ := Q
  let Δ := B - A
  let L := diagonal (fun j : Fin d ↦ lam (e j))
  let M := diagonal (fun j : Fin d ↦ μ (e j))
  let R := Y * L - A * Y
  let C := pᵀ * Y
  have hX := gram_submatrix_cols p e (orthogonal_transpose_mul P)
  have hY := gram_submatrix_cols q e (orthogonal_transpose_mul Q)
  change Xᵀ * X = 1 at hX
  change Yᵀ * Y = 1 at hY
  have hBY : B * Y = Y * M := by
    change B * q.submatrix id e = q.submatrix id e * M
    rw [mul_submatrix_cols, hQ]
    ext i j
    simp only [M, q, submatrix_apply, Matrix.mul_diagonal, id_eq]
  have hR : R = Δ * Y - Y * (M - L) := by
    change Y * L - A * Y = (B - A) * Y - Y * (M - L)
    rw [Matrix.sub_mul, Matrix.mul_sub, hBY]
    abel
  have hAt : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial, hA.eq]
  have hpA : pᵀ * A = diagonal lam * pᵀ := by
    simpa only [transpose_mul, hAt, diagonal_transpose] using
      congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Zᵀ) hP
  have hrotate : pᵀ * R = C * L - diagonal lam * C := by
    change pᵀ * (Y * L - A * Y) = _
    rw [Matrix.mul_sub, ← Matrix.mul_assoc pᵀ Y L, ← Matrix.mul_assoc pᵀ A Y,
      hpA, Matrix.mul_assoc (diagonal lam) pᵀ Y]
  have hentry (i : Fin n) (j : Fin d) : (pᵀ * R) i j = (lam (e j) - lam i) * C i j := by
    rw [hrotate]
    simp only [L, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  obtain ⟨O, hAlign⟩ := (principalAngles_alignment X Y hX hY).2
  let I := (Finset.univ : Finset (Fin d)).map e
  have hsinComp : sinPrincipalAnglesNorm X Y ^ 2 = ∑ i ∈ Iᶜ, ∑ j, C i j ^ 2 :=
    sinPrincipalAnglesNorm_sq_eq_sum_compl P e Y hY
  have hlow : δ ^ 2 * sinPrincipalAnglesNorm X Y ^ 2 ≤ ‖R‖ ^ 2 := calc
    _ = ∑ i ∈ Iᶜ, ∑ j, δ ^ 2 * C i j ^ 2 := by rw [hsinComp]; simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ Iᶜ, ∑ j, (pᵀ * R) i j ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hi' : i ∉ Set.range e := by
        rintro ⟨l, rfl⟩
        exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)
      calc
        _ ≤ |lam (e j) - lam i| ^ 2 * C i j ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hgap i hi' j) 2) (sq_nonneg _)
        _ = _ := by rw [sq_abs, hentry, mul_pow]
    _ ≤ ‖pᵀ * R‖ ^ 2 := by
      rw [frob_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by
      apply congrArg (fun x : ℝ ↦ x ^ 2)
      apply frobenius_norm_mul_of_orthonormalCols
      simpa only [transpose_transpose] using orthogonal_mul_transpose P
  have hres : sinPrincipalAnglesNorm X Y ≤ ‖R‖ / δ := by
    apply (le_div_iff₀ hδ).mpr
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [mul_pow, mul_comm (sinPrincipalAnglesNorm X Y ^ 2)] using hlow
  -- Transfer both eigenvalue estimates from the complex Hermitian providers.
  let Ac := complexify A
  let Bc := complexify B
  have hAc : Ac.IsHermitian := hermitian_complexify hA
  have hBc : Bc.IsHermitian := hermitian_complexify hB
  have hlamc := complexify_eigenvalues hA P lam hlam hP
  have hμc := complexify_eigenvalues hB Q μ hμ hQ
  have hΔc : complexify Δ = Bc - Ac := complexify_sub B A
  have hWeyl (i : Fin n) : |μ i - lam i| ≤ ‖Δ.toEuclideanLin.toContinuousLinearMap‖ := by
    have h := weyl_eigenvalue_perturbation_le Bc Ac hBc hAc i
    change |(isSymmetric_toEuclideanLin_iff.mpr hBc).eigenvalues finrank_euclideanSpace_fin i -
      (isSymmetric_toEuclideanLin_iff.mpr hAc).eigenvalues finrank_euclideanSpace_fin i| ≤
      ‖(Bc - Ac).toEuclideanLin.toContinuousLinearMap‖ at h
    rw [hμc, hlamc, ← hΔc] at h
    exact h.trans (complexify_opNorm_le Δ)
  have hHW : (∑ i, (μ i - lam i) ^ 2) ≤ ‖Δ‖ ^ 2 := by
    have h := hoffman_wielandt_hermitian Bc Ac hBc hAc
    change (∑ i,
      ((isSymmetric_toEuclideanLin_iff.mpr hBc).eigenvalues finrank_euclideanSpace_fin i -
        (isSymmetric_toEuclideanLin_iff.mpr hAc).eigenvalues finrank_euclideanSpace_fin i) ^ 2) ≤
      ∑ i, ∑ j, Complex.normSq (Bc i j - Ac i j) at h
    rw [hμc, hlamc] at h
    rw [frob_sq]
    simpa only [Bc, Ac, Δ, complexify, Matrix.map_apply, Matrix.sub_apply, ← Complex.ofReal_sub,
      Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, pow_two]
      using h
  -- Each summand of the residual satisfies both bounds separately.
  let op := ‖Δ.toEuclideanLin.toContinuousLinearMap‖
  have hΔop : ‖Δ * Y‖ ≤ Real.sqrt (d : ℝ) * op := frob_mul_le_sqrt_card_opNorm Δ Y hY
  have hΔfrob : ‖Δ * Y‖ ≤ ‖Δ‖ := by
    change ‖Δ * q.submatrix id e‖ ≤ _
    rw [mul_submatrix_cols]
    exact (frob_submatrix_cols_le (Δ * q) e).trans_eq
      (frob_mul_right Δ q (orthogonal_mul_transpose Q))
  have hdiag : M - L = diagonal (fun j : Fin d ↦ μ (e j) - lam (e j)) := by
    ext i j
    by_cases hij : i = j <;> simp [M, L, hij]
  have hdiagSq : ‖Y * (M - L)‖ ^ 2 = ∑ j, (μ (e j) - lam (e j)) ^ 2 := by
    rw [frobenius_norm_mul_of_orthonormalCols Y _ hY, hdiag, frob_sq_diagonal]
  have hYop : ‖Y * (M - L)‖ ≤ Real.sqrt (d : ℝ) * op := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [hdiagSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      _ ≤ ∑ _j : Fin d, op ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hWeyl (e j)) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hYfrob : ‖Y * (M - L)‖ ≤ ‖Δ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hdiagSq]
    exact (sum_sq_embedding_le e (fun i ↦ μ i - lam i)).trans hHW
  have htriangle : ‖R‖ ≤ ‖Δ * Y‖ + ‖Y * (M - L)‖ := by rw [hR]; exact norm_sub_le _ _
  have hb : ‖R‖ ≤ 2 * b := by
    change ‖R‖ ≤ 2 * min (Real.sqrt (d : ℝ) * op) ‖Δ‖
    by_cases h : Real.sqrt (d : ℝ) * op ≤ ‖Δ‖
    · rw [min_eq_left h, two_mul]
      exact htriangle.trans (add_le_add hΔop hYop)
    · rw [min_eq_right (le_of_not_ge h), two_mul]
      exact htriangle.trans (add_le_add hΔfrob hYfrob)
  have hs : sinPrincipalAnglesNorm X Y ≤ 2 * b / δ :=
    hres.trans (div_le_div_of_nonneg_right hb hδ.le)
  refine ⟨hs, O, hAlign.trans ?_⟩
  calc
    _ ≤ Real.sqrt 2 * (2 * b / δ) := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := by ring

end Matrix
