/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.Negacyclic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex skew-circulants and their odd Fourier frequencies

In the first-row convention the matrix is the transpose of multiplication in the negacyclic
power basis. Evaluation at a root of $X^n+1$ is a left eigenvector of multiplication, hence a
right eigenvector after transposition. The ratios of the odd roots are ordinary roots of unity,
so these vectors become an orthonormal basis after dividing by $\sqrt n$.
-/

open Matrix Finset Polynomial NegacyclicRing

namespace Matrix.SkewCirculant

variable {n : ℕ} [NeZero n]
private noncomputable def sigma (n : ℕ) : ℂ := Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)
private noncomputable def z (j : Fin n) : ℂ := sigma n ^ (2 * j.val + 1)
private noncomputable def t (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹
private noncomputable def U (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ t n * z j ^ i.val
private noncomputable def M (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  if h : i.val ≤ j.val then a ⟨j.val - i.val, by omega⟩ else -a ⟨n + j.val - i.val, by omega⟩
private def ev (a : Fin n → ℂ) (w : ℂ) : ℂ := ∑ i, a i * w ^ i.val

private theorem sigma_prim : IsPrimitiveRoot (sigma n) (2 * n) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  convert Complex.isPrimitiveRoot_exp (2 * n) (Nat.mul_ne_zero (by omega) (NeZero.ne n)) using 1
  unfold sigma; congr 1; push_cast; field_simp

private theorem sigma_pow : sigma n ^ n = -1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  unfold sigma
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1; push_cast; field_simp

private theorem z_pow (j : Fin n) : z j ^ n = -1 := by
  rw [z, ← pow_mul, Nat.mul_comm, pow_mul, sigma_pow]
  exact Odd.neg_one_pow ⟨j.val, by omega⟩

private theorem z_inj : Function.Injective (z : Fin n → ℂ) := by
  intro i j h
  have he := sigma_prim.pow_inj (by omega : 2 * i.val + 1 < 2 * n)
    (by omega : 2 * j.val + 1 < 2 * n) h
  exact Fin.ext (by omega)

omit [NeZero n] in
private theorem znorm (j : Fin n) : ‖z j‖ = 1 := by
  simp only [z, norm_pow, sigma, Complex.norm_exp_ofReal_mul_I, one_pow]

-- Evaluation at an odd root factors through the negacyclic quotient.
private theorem adjoin_eval (w : ℂ) (hw : w ^ n = -1) (b : NegacyclicRing ℂ n) (i : Fin n) :
    (∑ j : Fin n, rot b j i * w ^ j.val) = w ^ i.val * ev (coeffEquiv ℂ n b) w := by
  let f : ℂ[X] := X ^ n + 1
  have hroot : f.eval₂ (AlgHom.id ℂ ℂ) w = 0 := by simp [f, hw]
  let F := AdjoinRoot.liftAlgHom f (AlgHom.id ℂ ℂ) w hroot
  have evalb (c : NegacyclicRing ℂ n) : F c = ev (coeffEquiv ℂ n c) w := by
    conv_lhs => rw [← NegacyclicRing.sum_coeffEquiv_smul c]
    simp [ev, map_sum, map_smul, F, f, smul_eq_mul]
  change ev (coeffEquiv ℂ n (AdjoinRoot.root f ^ i.val * b)) w = _
  rw [← evalb, map_mul, map_pow, evalb b]
  simp [F]

private theorem coef_shift (b : NegacyclicRing ℂ n) (i j : Fin n) :
    rot b j i = (∑ k : Fin n, if i.val + k.val = j.val then coeffEquiv ℂ n b k else 0) -
      ∑ k : Fin n, if i.val + k.val = j.val + n then coeffEquiv ℂ n b k else 0 := by
  let root := AdjoinRoot.root (X ^ n + 1 : ℂ[X])
  have hx : root ^ i.val * b = ∑ k : Fin n, coeffEquiv ℂ n b k • root ^ (i.val + k.val) := by
    conv_lhs => rw [← NegacyclicRing.sum_coeffEquiv_smul b]
    simp only [Finset.mul_sum, mul_smul_comm, pow_add, root]
  change coeffEquiv ℂ n (root ^ i.val * b) j = _
  rw [hx, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, root, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [coeffEquiv_root_pow ℂ (by omega : i.val + k.val < 2 * n) j, mul_sub]
  simp only [mul_ite, mul_one, mul_zero]

-- Expand a rotated column in the power basis. Exactly one coefficient survives, with its wrap sign.
private theorem rotation (a : Fin n → ℂ) : M a = (rot ((coeffEquiv ℂ n).symm a))ᵀ := by
  ext i j
  rw [transpose_apply, coef_shift]
  simp only [LinearEquiv.apply_symm_apply]
  by_cases h : i.val ≤ j.val
  · let l : Fin n := ⟨j.val - i.val, by omega⟩
    have he (k : Fin n) : i.val + k.val = j.val ↔ k = l := by simp only [l, Fin.ext_iff]; omega
    have hz (k : Fin n) : i.val + k.val ≠ j.val + n := by omega
    simp [M, h, he, hz, l]
  · let l : Fin n := ⟨n + j.val - i.val, by omega⟩
    have he (k : Fin n) : i.val + k.val = j.val + n ↔ k = l := by simp only [l, Fin.ext_iff]; omega
    have hz (k : Fin n) : i.val + k.val ≠ j.val := by omega
    simp [M, h, he, hz, l]

omit [NeZero n] in
private theorem z_star (j : Fin n) : star (z j) * z j = 1 := by
  simpa only [Complex.star_def, znorm, Complex.ofReal_one, one_pow] using Complex.conj_mul' (z j)

-- Two different odd frequencies give a nontrivial nth root in the inner product.
private theorem tsum (j k : Fin n) : (∑ i : Fin n, (star (z j) * z k) ^ i.val) =
    if j = k then (n : ℂ) else 0 := by
  classical
  by_cases hj : j = k
  · subst k; rw [z_star]; simp
  · simp only [hj, ite_false, Fin.sum_univ_eq_sum_range]
    let r := star (z j) * z k
    have hpow : r ^ n = 1 := by
      simp only [r, mul_pow, ← star_pow, z_pow, star_neg, star_one, neg_mul_neg, one_mul]
    have hne : r ≠ 1 := by
      intro he
      have h := congrArg (fun x : ℂ ↦ x * z j) he
      change star (z j) * z k * z j = 1 * z j at h
      rw [mul_right_comm, z_star, one_mul, one_mul] at h
      exact hj (z_inj h.symm)
    have he := geom_sum_mul r n
    rw [hpow, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

omit [NeZero n] in
private theorem t_scale : star (t n) * t n = (n : ℂ)⁻¹ := by
  have h : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  simp only [t, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← _root_.mul_inv_rev, h]

private theorem unitary_columns : (U n)ᴴ * U n = 1 := by
  ext j k
  rw [Matrix.mul_apply]
  calc
    _ = (star (t n) * t n) * ∑ i : Fin n, (star (z j) * z k) ^ i.val := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      simp only [U, conjTranspose_apply, star_mul, star_pow, mul_pow]
      ring
    _ = _ := by
      rw [t_scale, tsum, Matrix.one_apply]
      split_ifs <;> simp [NeZero.ne n]

private theorem eigen (a : Fin n → ℂ) : M a * U n = U n * diagonal (fun j ↦ ev a (z j)) := by
  ext i j
  rw [Matrix.mul_diagonal, rotation, Matrix.mul_apply]
  let b := (coeffEquiv ℂ n).symm a
  have he := adjoin_eval (z j) (z_pow j) b i
  calc
    _ = t n * ∑ k : Fin n, rot b k i * z j ^ k.val := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro k _
      change _ * (t n * _) = t n * (_ * _)
      rw [mul_left_comm]; rfl
    _ = _ := by rw [he]; simp only [b, LinearEquiv.apply_symm_apply, U]; ring

private theorem all_data (a : Fin n → ℂ) :
    M a = U n * diagonal (fun j ↦ ev a (z j)) * (U n)ᴴ ∧
    (M a).charpoly = ∏ j : Fin n, (X - C (ev a (z j))) := by
  have hu : U n * (U n)ᴴ = 1 := mul_eq_one_comm.mp unitary_columns
  have hd : M a = U n * diagonal (fun j ↦ ev a (z j)) * (U n)ᴴ := by
    rw [← eigen, Matrix.mul_assoc, hu, Matrix.mul_one]
  refine ⟨hd, ?_⟩
  rw [hd, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_columns, Matrix.one_mul,
    Matrix.charpoly_diagonal]


/-- **Unitary Fourier diagonalization and characteristic polynomial of a complex skew-circulant.**

For $n\ge1$, the matrix $S$ with first row $a_0,\ldots,a_{n-1}$ shifts each row one step to
the right, negating the entry that wraps around. Put $\sigma=e^{\pi i/n}$,
$z_j=\sigma^{2j+1}$ and $\lambda_j=\sum_{k=0}^{n-1}a_k z_j^k$. In zero-based indices,
$U_{ij}=z_j^i/\sqrt n$ gives a unitary matrix with $SU=U\operatorname{diag}(\lambda_j)$.
The matrix $S$ is the transpose of negacyclic multiplication in the coefficient basis, and
its characteristic polynomial is $\prod_{j=0}^{n-1}(X-\lambda_j)$. Equal values at different
frequencies contribute separate factors.

Source: K. R. Driessel, *A Relation Between Some Special Centro-Skew, Near-Toeplitz,
Tridiagonal Matrices and Circulant Matrices*,
[arXiv:1102.1953v2](https://arxiv.org/pdf/1102.1953v2#page=6), definition of the skew-circulant and
Propositions 8–12, p. 6. The unitary normalization is explicit here. The identification with
negacyclic multiplication and the characteristic-polynomial product are proved here. -/
public theorem diagonalization {n : ℕ} [NeZero n] (a : Fin n → ℂ) :
    let S : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
      if h : i.val ≤ j.val then a ⟨j.val - i.val, by omega⟩ else -a ⟨n + j.val - i.val, by omega⟩
    let σ := Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)
    let w := fun j : Fin n ↦ σ ^ (2 * j.val + 1)
    let F : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ ((Real.sqrt n : ℝ) : ℂ)⁻¹ * w j ^ i.val
    let d := fun j : Fin n ↦ ∑ k : Fin n, a k * w j ^ k.val
    S = (NegacyclicRing.rot ((NegacyclicRing.coeffEquiv ℂ n).symm a))ᵀ ∧
      (∀ j, w j ^ n = -1) ∧ Function.Injective w ∧ Fᴴ * F = 1 ∧ F * Fᴴ = 1 ∧
      S * F = F * diagonal d ∧ S = F * diagonal d * Fᴴ ∧
      S.charpoly = ∏ j : Fin n, (X - C (d j)) := by
  exact ⟨rotation a, z_pow, z_inj, unitary_columns, mul_eq_one_comm.mp unitary_columns,
    eigen a, all_data a⟩

end Matrix.SkewCirculant
