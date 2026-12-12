/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Hermitian
import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic-mean error bound for a positive definite maximum-volume principal cross

The residual is positive semidefinite, so its largest absolute entry is diagonal. For a diagonal
entry outside the pivot, a one-coordinate border expresses the error as a determinant ratio.
Maximality bounds the diagonal cofactors of the border; interlacing on a coordinate subspace
then compares its inverse trace to the reciprocals of the largest eigenvalues of the full matrix.
-/

public section

open MathlibExt.Analysis.InnerProductSpace.CourantFischer

namespace Matrix
namespace PrincipalCross

private noncomputable abbrev lam {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.PosDef) : Fin n → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr h.isHermitian).eigenvalues finrank_euclideanSpace_fin

private lemma eig_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef) (i : Fin n) :
    0 < lam h i := by
  let hs := isSymmetric_toEuclideanLin_iff.mpr h.isHermitian
  let b := hs.eigenvectorBasis finrank_euclideanSpace_fin
  have eig : A *ᵥ (b i).ofLp = lam h i • (b i).ofLp :=
    congrArg WithLp.ofLp (hs.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
  have ne : (b i).ofLp ≠ 0 := fun hz ↦ b.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hz)
  have pos := h.dotProduct_mulVec_pos ne
  have one : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by
    have hi : inner ℝ (b i) (b i) = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hi
  simpa only [star_trivial, eig, dotProduct_smul, smul_eq_mul, one, mul_one] using pos

private lemma trace_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef) :
    A⁻¹.trace = ∑ i, (lam h i)⁻¹ := by
  let hs := isSymmetric_toEuclideanLin_iff.mpr h.isHermitian
  let b := hs.eigenvectorBasis finrank_euclideanSpace_fin
  let T := A⁻¹.toEuclideanLin
  have tr : A⁻¹.trace = LinearMap.trace ℝ _ T := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    simp only [T, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [tr, LinearMap.trace_eq_sum_inner T b]; apply Finset.sum_congr rfl; intro i _
  have eig : A *ᵥ (b i).ofLp = lam h i • (b i).ofLp :=
    congrArg WithLp.ofLp (hs.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
  have inv : T (b i) = (lam h i)⁻¹ • b i := by
    apply WithLp.ofLp_injective
    change A⁻¹ *ᵥ (b i).ofLp = (lam h i)⁻¹ • (b i).ofLp
    have id := congrArg (fun v ↦ A⁻¹ *ᵥ v) eig
    change A⁻¹ *ᵥ (A *ᵥ (b i).ofLp) = A⁻¹ *ᵥ (lam h i • (b i).ofLp) at id
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), one_mulVec,
      mulVec_smul] at id
    conv_rhs => rw [id, inv_smul_smul₀ (eig_pos h i).ne']
  rw [inv, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]

private abbrev sel {p n : ℕ} (f : Fin p ↪ Fin n) : Matrix (Fin p) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix f id

private lemma sandwich {p n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin p ↪ Fin n) :
    (sel f) * A * (sel f)ᵀ = A.submatrix f f := by
  ext i j; simp [sel, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite]

-- The one-sided interlacing inequality for a principal submatrix of arbitrary size.
private lemma interlace {p n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef)
    (f : Fin p ↪ Fin n) (pn : p ≤ n) (i : Fin p) :
    lam (h.submatrix f.injective) i ≤ lam h (Fin.castLE pn i) := by
  let J := (sel f)ᵀ.toEuclideanLin
  let P := (sel f).toEuclideanLin
  have adj : J.adjoint = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      (toEuclideanLin_conjTranspose_eq_adjoint (sel f)ᵀ).symm
  have JJ : sel f * (sel f)ᵀ = 1 := by
    ext i j; simp [sel, Matrix.mul_apply, Matrix.one_apply, mul_ite, f.injective.eq_iff]
  have left : P ∘ₗ J = LinearMap.id := by
    change (sel f).toLpLin 2 2 ∘ₗ (sel f)ᵀ.toLpLin 2 2 = _
    rw [← toLpLin_mul, JJ]; change (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin = _
    rw [toEuclideanLin_eq_toLin_orthonormal, toLin_one]
  have act (x) : P (J x) = x := DFunLike.congr_fun left x
  have isom : ∀ x y, inner ℝ (J x) (J y) = inner ℝ x y := by
    intro x y; rw [← LinearMap.adjoint_inner_right, adj, act]
  let I := J.isometryOfInner isom
  have form (x) : rayleighForm A.toEuclideanLin (J x) =
      rayleighForm (A.submatrix f f).toEuclideanLin x := by
    have eq : (A.submatrix f f).toEuclideanLin = P ∘ₗ A.toEuclideanLin ∘ₗ J := by
      rw [← sandwich A f]; simp only [toEuclideanLin, toLpLin_mul 2 2 2, LinearMap.comp_assoc]; rfl
    simp only [rayleighForm, eq, LinearMap.comp_apply, ← adj, LinearMap.adjoint_inner_left]
  let hs := isSymmetric_toEuclideanLin_iff.mpr h.isHermitian
  let bs := isSymmetric_toEuclideanLin_iff.mpr (h.submatrix f.injective).isHermitian
  obtain ⟨W, dim, lo, _⟩ := exists_head_submodule bs finrank_euclideanSpace_fin i.isLt
  have imageDim : Module.finrank ℝ (W.map J) = i.val + 1 :=
    (Submodule.equivMapOfInjective J I.injective W).finrank_eq.symm.trans dim
  obtain ⟨_, ⟨x, hx, rfl⟩, normx, hi⟩ := exists_unit_le_of_submodule hs finrank_euclideanSpace_fin
    (i.isLt.trans_le pn) (W.map J) imageDim
  have norm : ‖x‖ = 1 := (I.norm_map x).symm.trans normx
  exact (lo x hx norm).trans ((form x).symm.le.trans hi)

private abbrev pivot {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (e : Fin r ↪ Fin n) :=
  A.submatrix e e
private noncomputable abbrev remainder {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin r ↪ Fin n) :=
  A - A.submatrix id e * (pivot A e)⁻¹ * A.submatrix e id

private lemma residual_psd {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef)
    (e : Fin r ↪ Fin n) : (remainder A e).PosSemidef := by
  let I := sel e
  let U := pivot A e
  let R := A.submatrix e id
  let C := A.submatrix id e
  let D := remainder A e
  let F := 1 - Iᵀ * U⁻¹ * R
  have cu : I * C = U := by
    ext i j; simp [I, C, U, pivot, sel, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  have ar : I * A = R := by ext i j; simp [I, R, sel, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  have ac : A * Iᵀ = C := by ext i j; simp [I, C, sel, Matrix.mul_apply, Matrix.one_apply, mul_ite]
  have u : IsUnit U.det := isUnit_iff_ne_zero.mpr (h.submatrix e.injective).det_pos.ne'
  have af : A * F = D := by
    change A * (1 - Iᵀ * U⁻¹ * R) = A - C * U⁻¹ * R
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ac]
  have zero : I * D = 0 := by
    change I * (A - C * U⁻¹ * R) = 0
    rw [Matrix.mul_sub, ar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cu, mul_nonsing_inv _ u,
      Matrix.one_mul, sub_self]
  have fix : Fᵀ * D = D := by
    change (1 - Iᵀ * U⁻¹ * R)ᵀ * D = D
    rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc, zero, Matrix.mul_zero, sub_zero]
  have psd := h.posSemidef.conjTranspose_mul_mul_same F
  change D.PosSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc Fᵀ A F,
    af, fix] using psd

private lemma abs_le_of_diag {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hd : D.PosSemidef)
    {c : ℝ} (diag : ∀ i, D i i ≤ c) (i j : Fin n) : |D i j| ≤ c := by
  let x : Fin n → ℝ := Pi.single i 1
  let y : Fin n → ℝ := Pi.single j 1
  have plus := hd.dotProduct_mulVec_nonneg (x + y)
  have minus := hd.dotProduct_mulVec_nonneg (x - y)
  simp only [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, mulVec_sub, sub_dotProduct,
    dotProduct_sub, x, y, mulVec_single_one, single_dotProduct, one_mul] at plus minus
  change 0 ≤ D i i + D j i + (D i j + D j j) at plus
  change 0 ≤ D i i - D j i - (D i j - D j j) at minus
  have eq : D j i = D i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hd.isHermitian.isSymm.eq
  exact abs_le.mpr ⟨by linarith [diag i, diag j], by linarith [diag i, diag j]⟩

-- A fresh diagonal residual entry times the pivot determinant is the bordered determinant.
private lemma diag_det {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef)
    (e : Fin r ↪ Fin n) (i : Fin n) (hi : i ∉ Set.range e) :
    (pivot A (Fin.Embedding.snoc e hi)).det = (pivot A e).det * remainder A e i i := by
  let f := Fin.Embedding.snoc e hi
  let b := A.submatrix e (fun _ : Fin 1 ↦ i)
  let c := A.submatrix (fun _ : Fin 1 ↦ i) e
  let d := A.submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)
  let p : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  have l (j : Fin r) : p (Sum.inl j) = j.castSucc := rfl
  have z (j : Fin 1) : p (Sum.inr j) = Fin.last r := by fin_cases j; apply Fin.ext; simp [p]
  have blocks : (pivot A f).submatrix p p = fromBlocks (pivot A e) b c d := by
    ext j k; cases j <;> cases k <;> simp only [pivot, b, c, d, submatrix_apply, l, z, f,
      Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  let _ := (pivot A e).invertibleOfIsUnitDet
    (isUnit_iff_ne_zero.mpr (h.submatrix e.injective).det_pos.ne')
  change (pivot A f).det = _
  rw [← det_submatrix_equiv_self p, blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_fin_one]
  rfl

end PrincipalCross

open PrincipalCross in
/-- **Harmonic-mean error bound for a maximum-volume positive definite principal cross.**
For a real positive definite matrix $A$, choose a principal $r\times r$ pivot $U$ with
maximal determinant among principal submatrices of its size, where $r<n$. Write $C,R$
for the corresponding columns and rows and list the eigenvalues of $A$ in decreasing order.
Every entry of $A-CU^{-1}R$ is bounded in absolute value by the harmonic mean of the largest
$r+1$ eigenvalues: $(r + 1)/(\lambda_1^{-1}+\cdots+\lambda_{r+1}^{-1})$.

Source: F. de Hoog and M. Hegland, *A note on error bounds for pseudo skeleton approximations
of matrices*, Linear Algebra and its Applications 669 (2023), 102–117,
doi:10.1016/j.laa.2023.03.024; read in arXiv:2107.01819v2 (https://arxiv.org/pdf/2107.01819v2),
§2, Theorem 3 and the preceding definitions, p. 3; (2)–(4) and the interlacing argument,
pp. 4–5. The zero pivot size is derived here. -/
theorem abs_principal_cross_error_le_harmonic {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.PosDef) (hr : r < n) (e : Fin r ↪ Fin n)
    (maximal : ∀ f : Fin r ↪ Fin n, (A.submatrix f f).det ≤ (A.submatrix e e).det)
    (i j : Fin n) :
    let ev := (isSymmetric_toEuclideanLin_iff.mpr h.isHermitian).eigenvalues
      finrank_euclideanSpace_fin
    |(A - A.submatrix id e * (A.submatrix e e)⁻¹ * A.submatrix e id) i j| ≤
      (r + 1 : ℝ) / ∑ t : Fin (r + 1), (ev (Fin.castLE hr t))⁻¹ := by
  intro ev
  let U := pivot A e
  let D := remainder A e
  let s := ∑ t : Fin (r + 1), (lam h (Fin.castLE hr t))⁻¹
  have pos : 0 < s := Finset.sum_pos (fun t _ ↦ inv_pos.mpr (eig_pos h _)) Finset.univ_nonempty
  have hu : 0 < U.det := (h.submatrix e.injective).det_pos
  change |D i j| ≤ (r + 1 : ℝ) / s
  apply abs_le_of_diag (residual_psd h e) _ i j
  intro a; by_cases ha : a ∈ Set.range e
  · obtain ⟨p, rfl⟩ := ha
    have fit : ((A.submatrix id e * U⁻¹) * A.submatrix e id) (e p) (e p) = A (e p) (e p) := by
      change ((U * U⁻¹) * A.submatrix e id) p (e p) = _
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu.ne'), Matrix.one_mul]; rfl
    change A (e p) (e p) - _ ≤ _; rw [fit, sub_self]; positivity
  let f := Fin.Embedding.snoc e ha
  let B := pivot A f
  have hb : B.PosDef := h.submatrix f.injective
  have comp : s ≤ B⁻¹.trace := by
    rw [trace_inv hb]; apply Finset.sum_le_sum; intro t _
    exact inv_anti₀ (eig_pos hb t) (interlace h f hr t)
  have cof (t : Fin (r + 1)) : B.adjugate t t ≤ U.det := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    have sign : (-1 : ℝ) ^ (t.val + t.val) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [sign, one_mul]; exact maximal (t.succAboveOrderEmb.toEmbedding.trans f)
  have sum : B.adjugate.trace ≤ (r + 1 : ℝ) * U.det := by
    calc _ ≤ ∑ _t : Fin (r + 1), U.det := Finset.sum_le_sum fun t _ ↦ cof t
         _ = _ := by simp
  have adj : B.adjugate = B.det • B⁻¹ := by
    have eq := congrArg (· * B⁻¹) (adjugate_mul B)
    rwa [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),
      Matrix.mul_one, smul_mul_assoc, Matrix.one_mul] at eq
  rw [adj, trace_smul, smul_eq_mul] at sum
  have ds : D a a = B.det / U.det := (eq_div_iff hu.ne').mpr (by
    rw [mul_comm]; exact (diag_det h e a ha).symm)
  change D a a ≤ (r + 1 : ℝ) / s
  rw [ds]; apply (le_div_iff₀ pos).mpr; rw [div_mul_eq_mul_div]; apply (div_le_iff₀ hu).mpr
  exact (mul_le_mul_of_nonneg_left comp hb.det_pos.le).trans sum

end Matrix
