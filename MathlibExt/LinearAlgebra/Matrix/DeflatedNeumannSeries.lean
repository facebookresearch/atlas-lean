/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The deflated Neumann series of a symmetric matrix with a dominant simple eigenvalue `1`

Let `A` be a real symmetric matrix and `ψ` a unit vector with `A ψ = ψ`, and suppose that the
eigenvalue `1` is simple and dominant: every real eigenvector of `A` is a multiple of `ψ` or
belongs to an eigenvalue of modulus `< 1` (`Matrix.IsSimpleDominantUnitEigenvector`). Removing
the stationary projector gives the *deflation* `Ã = A - ψ ψᵀ`. Then every eigenvalue of `Ã` lies
in `(-1, 1)`, `I - Ã` is invertible, and the series of powers of `Ã` converges:

`∑_{t ≥ 1} Ã^t = (I - Ã)⁻¹ - I = ∑_{k ≠ k₀} (λ_k / (1 - λ_k)) ψ_k ψ_kᵀ`,

where `(λ_k, ψ_k)_k` is any orthonormal eigenbasis of `A` and `ψ_{k₀} = ±ψ` is its eigenvector
for the eigenvalue `1`. The rows of this matrix are Euclidean images of the coordinates
`x ↦ (λ_k / (1 - λ_k) ψ_k(x))_{k ≠ k₀}` (a diffusion-map embedding summed over all times):
`Matrix.sum_sq_sub_rows_sum_smul_vecMulVec`.

## Main definitions

* `Matrix.deflation A ψ`: the matrix `A - ψ ψᵀ`.
* `Matrix.IsSimpleDominantUnitEigenvector A ψ`: `ψ ⬝ ψ = 1`, `A ψ = ψ`, and every real eigenvector
  of `A` is a multiple of `ψ` or has an eigenvalue of modulus `< 1`.

## Main results

* `Matrix.sum_vecMulVec_orthonormalBasis`, `Matrix.eq_sum_smul_vecMulVec_of_mulVec_eq`: the
  resolution of the identity and the spectral decomposition along an orthonormal eigenbasis.
* `Matrix.hasSum_pow_succ_sum_smul_vecMulVec`, `Matrix.inv_one_sub_sum_smul_vecMulVec`: the
  Neumann series of a matrix `∑_k c_k ψ_k ψ_kᵀ` with all `|c_k| < 1`.
* `Matrix.IsSimpleDominantUnitEigenvector.deflation_eq_of_mulVec_eq_self`: the deflation does
  not depend on the choice of the unit eigenvector `±ψ`.
* `Matrix.IsSimpleDominantUnitEigenvector.abs_lt_one_of_mulVec_deflation`,
  `Matrix.IsSimpleDominantUnitEigenvector.spectrum_deflation_subset`,
  `Matrix.IsSimpleDominantUnitEigenvector.spectralRadius_deflation_lt_one`,
  `Matrix.IsSimpleDominantUnitEigenvector.spectralRadius_map_ofReal_deflation_lt_one`: the
  eigenvalues of the deflation lie in `(-1, 1)`, and its spectral radius, over `ℝ` and over `ℂ`,
  is `< 1`.
* `Matrix.IsSimpleDominantUnitEigenvector.isUnit_one_sub_deflation`: `I - Ã` is invertible, and
  `Matrix.eq_nonsing_inv_of_mul_mul_eq_self`: every generalized inverse of an invertible matrix,
  the Moore–Penrose inverse included, is its inverse.
* `Matrix.IsSimpleDominantUnitEigenvector.hasSum_pow_succ_deflation`: `∑_{t ≥ 1} Ã^t` converges to
  `(I - Ã)⁻¹ - I`.
* `Matrix.IsSimpleDominantUnitEigenvector.exists_spectral_deflation`: the spectral form of the sum
  along any orthonormal eigenbasis of `A`.

## References

* X. Sun, J. Zhang, Q. Nie, *Inferring latent temporal progression and regulatory networks from
  cross-sectional transcriptomic data of cancer samples*, PLoS Computational Biology 17(3)
  (2021), e1008379, Methods, Eq. (7), which applies this series to the symmetric transition
  matrix of a diffusion map. DOI 10.1371/journal.pcbi.1008379, PMCID PMC7968745.
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι : Type*}

section Fintype

variable [Fintype ι]

/-! ### Orthonormal bases of `EuclideanSpace ℝ ι` as families of coordinate vectors -/

/-- The coordinate vectors `⇑(b k) : ι → ℝ` of an orthonormal basis `b` of `EuclideanSpace ℝ ι`
are orthonormal for the dot product. -/
theorem dotProduct_orthonormalBasis [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    ⇑(b i) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← b.inner_eq_ite i j, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- **Resolution of the identity.** For an orthonormal basis `b` of `EuclideanSpace ℝ ι`, the
rank-one matrices `ψ_k ψ_kᵀ` of its coordinate vectors `ψ_k = ⇑(b k)` sum to the identity. -/
theorem sum_vecMulVec_orthonormalBasis [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    ∑ k, vecMulVec ⇑(b k) ⇑(b k) = 1 := by
  ext i j
  have h := congrArg (fun v : EuclideanSpace ℝ ι => v i) (b.sum_repr' (EuclideanSpace.single j 1))
  simp only [EuclideanSpace.inner_single_right, one_mul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, conj_trivial,
    PiLp.single_apply] at h
  rw [Matrix.sum_apply, Matrix.one_apply, ← h]
  exact sum_congr rfl fun k _ => by rw [vecMulVec_apply, mul_comm]

/-- The rank-one projectors `ψ_k ψ_kᵀ` of an orthonormal basis are mutually orthogonal
idempotents. -/
theorem vecMulVec_orthonormalBasis_mul [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (k j : ι) :
    vecMulVec ⇑(b k) ⇑(b k) * vecMulVec ⇑(b j) ⇑(b j) =
      if k = j then vecMulVec ⇑(b k) ⇑(b k) else 0 := by
  rw [vecMulVec_mul_vecMulVec, dotProduct_orthonormalBasis]
  split_ifs with h
  · subst h
    rw [one_smul]
  · rw [zero_smul, vecMulVec_zero]

/-- Matrices that are diagonal along an orthonormal basis multiply coefficientwise:
`(∑_k a_k ψ_k ψ_kᵀ)(∑_k c_k ψ_k ψ_kᵀ) = ∑_k a_k c_k ψ_k ψ_kᵀ`. -/
theorem sum_smul_vecMulVec_mul (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a c : ι → ℝ) :
    (∑ k, a k • vecMulVec ⇑(b k) ⇑(b k)) * (∑ k, c k • vecMulVec ⇑(b k) ⇑(b k)) =
      ∑ k, (a k * c k) • vecMulVec ⇑(b k) ⇑(b k) := by
  classical
  rw [sum_mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single k]
  · rw [smul_mul_smul_comm, vecMulVec_orthonormalBasis_mul, ite_eq_left rfl]
  · intro j _ hjk
    rw [smul_mul_smul_comm, vecMulVec_orthonormalBasis_mul, ite_eq_right (Ne.symm hjk), smul_zero]
  · intro h
    exact absurd (mem_univ k) h

/-- **Powers along an orthonormal basis.** `(∑_k c_k ψ_k ψ_kᵀ)^n = ∑_k c_k^n ψ_k ψ_kᵀ` for every
`n`, the case `n = 0` being the resolution of the identity. -/
theorem sum_smul_vecMulVec_pow [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ)
    (n : ℕ) :
    (∑ k, c k • vecMulVec ⇑(b k) ⇑(b k)) ^ n = ∑ k, c k ^ n • vecMulVec ⇑(b k) ⇑(b k) := by
  induction n with
  | zero => simp [sum_vecMulVec_orthonormalBasis]
  | succ n ih =>
    rw [pow_succ, ih, sum_smul_vecMulVec_mul]
    simp only [pow_succ]

/-- **Spectral decomposition along an orthonormal eigenbasis.** If `B ψ_k = μ_k ψ_k` for the
coordinate vectors `ψ_k` of an orthonormal basis of `EuclideanSpace ℝ ι`, then
`B = ∑_k μ_k ψ_k ψ_kᵀ`. -/
theorem eq_sum_smul_vecMulVec_of_mulVec_eq (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    {B : Matrix ι ι ℝ} {μ : ι → ℝ} (hB : ∀ k, B *ᵥ ⇑(b k) = μ k • ⇑(b k)) :
    B = ∑ k, μ k • vecMulVec ⇑(b k) ⇑(b k) := by
  classical
  conv_lhs => rw [← mul_one B, ← sum_vecMulVec_orthonormalBasis b, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, hB, smul_vecMulVec]

/-- **The Neumann series along an orthonormal basis.** If `|c_k| < 1` for every `k`, then
`∑_{t ≥ 0} (∑_k c_k ψ_k ψ_kᵀ)^{t+1}` converges to `∑_k (c_k / (1 - c_k)) ψ_k ψ_kᵀ`. -/
theorem hasSum_pow_succ_sum_smul_vecMulVec [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    {c : ι → ℝ} (hc : ∀ k, |c k| < 1) :
    HasSum (fun t : ℕ => (∑ k, c k • vecMulVec ⇑(b k) ⇑(b k)) ^ (t + 1))
      (∑ k, (c k / (1 - c k)) • vecMulVec ⇑(b k) ⇑(b k)) := by
  simp only [sum_smul_vecMulVec_pow]
  refine hasSum_sum fun k _ => HasSum.smul_const ?_ _
  have h := (hasSum_geometric_of_abs_lt_one (hc k)).mul_left (c k)
  simpa only [← pow_succ', div_eq_mul_inv] using h

/-- **The resolvent at `1` along an orthonormal basis.** If `c_k ≠ 1` for every `k`, then
`(I - ∑_k c_k ψ_k ψ_kᵀ)⁻¹ - I = ∑_k (c_k / (1 - c_k)) ψ_k ψ_kᵀ`. -/
theorem inv_one_sub_sum_smul_vecMulVec [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    {c : ι → ℝ} (hc : ∀ k, c k ≠ 1) :
    (1 - ∑ k, c k • vecMulVec ⇑(b k) ⇑(b k))⁻¹ - 1 =
      ∑ k, (c k / (1 - c k)) • vecMulVec ⇑(b k) ⇑(b k) := by
  have hone : (1 : Matrix ι ι ℝ) = ∑ k, (1 : ℝ) • vecMulVec ⇑(b k) ⇑(b k) := by
    simp [sum_vecMulVec_orthonormalBasis]
  have hsub : 1 - ∑ k, c k • vecMulVec ⇑(b k) ⇑(b k) =
      ∑ k, (1 - c k) • vecMulVec ⇑(b k) ⇑(b k) := by
    conv_lhs => rw [hone]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => (sub_smul _ _ _).symm
  rw [sub_eq_iff_eq_add, inv_eq_right_inv]
  rw [hsub]
  conv_lhs => arg 2; rw [hone]
  rw [← sum_add_distrib]
  simp only [← add_smul, sum_smul_vecMulVec_mul]
  rw [hone]
  refine sum_congr rfl fun k _ => ?_
  have hk : 1 - c k ≠ 0 := sub_ne_zero.2 (hc k).symm
  congr 1
  field_simp
  ring

/-! ### Generalized inverses of an invertible matrix -/

/-- **A generalized inverse of an invertible matrix is its inverse.** If `det M ≠ 0` and
`M X M = M`, then `X = M⁻¹`. In particular the Moore–Penrose inverse `M†`, which satisfies
`M M† M = M`, equals `M⁻¹`. -/
theorem eq_nonsing_inv_of_mul_mul_eq_self [DecidableEq ι] {M X : Matrix ι ι ℝ} (hM : IsUnit M.det)
    (hX : M * X * M = M) : X = M⁻¹ := by
  calc X = M⁻¹ * (M * X * M) * M⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hM, mul_one, ← mul_assoc,
          nonsing_inv_mul _ hM, one_mul]
    _ = M⁻¹ := by rw [hX, nonsing_inv_mul _ hM, one_mul]

end Fintype

/-! ### Deflation -/

/-- **Deflation by a vector.** The matrix `A - ψ ψᵀ`, with entries `A x y - ψ x ψ y`. For a unit
eigenvector `ψ` of a symmetric matrix `A`, it replaces the eigenvalue of `ψ` by `0` and keeps the
others. -/
def deflation (A : Matrix ι ι ℝ) (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  A - vecMulVec ψ ψ

theorem deflation_apply (A : Matrix ι ι ℝ) (ψ : ι → ℝ) (x y : ι) :
    deflation A ψ x y = A x y - ψ x * ψ y :=
  rfl

/-- The deflation of a real symmetric matrix is Hermitian (that is, symmetric). -/
theorem isHermitian_deflation {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (ψ : ι → ℝ) :
    (deflation A ψ).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hA ⊢
  unfold deflation IsSymm
  rw [transpose_sub, transpose_vecMulVec, hA.eq]

variable [Fintype ι]

/-- **A unit eigenvector for a simple dominant eigenvalue `1`.** `ψ` is a unit vector
(`ψ ⬝ ψ = 1`) with `A ψ = ψ`, and every real eigenvector `v ≠ 0` of `A`, `A v = μ v`, is a real
multiple of `ψ` or has `|μ| < 1`. For a symmetric `A` this says that `1` is a simple eigenvalue
with eigenvector `ψ` and that every other eigenvalue lies in `(-1, 1)`. -/
structure IsSimpleDominantUnitEigenvector (A : Matrix ι ι ℝ) (ψ : ι → ℝ) : Prop where
  /-- `ψ` is a unit vector. -/
  dotProduct_self_eq_one : ψ ⬝ᵥ ψ = 1
  /-- `ψ` is an eigenvector of `A` for the eigenvalue `1`. -/
  mulVec_eq_self : A *ᵥ ψ = ψ
  /-- Every other real eigenvector belongs to an eigenvalue of modulus `< 1`. -/
  eq_smul_or_abs_lt_one : ∀ (μ : ℝ) (v : ι → ℝ), A *ᵥ v = μ • v → v ≠ 0 →
    (∃ c : ℝ, v = c • ψ) ∨ |μ| < 1

namespace IsSimpleDominantUnitEigenvector

variable {A : Matrix ι ι ℝ} {ψ : ι → ℝ}

theorem ne_zero (h : IsSimpleDominantUnitEigenvector A ψ) : ψ ≠ 0 := by
  rintro rfl
  simpa using h.dotProduct_self_eq_one

/-- **The deflation does not depend on the sign of `ψ`.** Every unit eigenvector `φ` of `A` for
the eigenvalue `1` is `± ψ`, so `A - φ φᵀ = A - ψ ψᵀ`. -/
theorem deflation_eq_of_mulVec_eq_self (h : IsSimpleDominantUnitEigenvector A ψ) {φ : ι → ℝ}
    (hφ : φ ⬝ᵥ φ = 1) (hAφ : A *ᵥ φ = φ) : deflation A φ = deflation A ψ := by
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at hφ
  obtain ⟨c, rfl⟩ := (h.eq_smul_or_abs_lt_one 1 φ (by rw [one_smul, hAφ]) hφ0).resolve_right
    (by simp)
  have hc : c * c = 1 := by
    rwa [smul_dotProduct, dotProduct_smul, h.dotProduct_self_eq_one, smul_eq_mul, smul_eq_mul,
      mul_one] at hφ
  rw [deflation, deflation, smul_vecMulVec, vecMulVec_smul, smul_smul, hc, one_smul]

/-- The deflation annihilates `ψ`: `(A - ψ ψᵀ) ψ = 0`. -/
theorem deflation_mulVec_self (h : IsSimpleDominantUnitEigenvector A ψ) :
    deflation A ψ *ᵥ ψ = 0 := by
  rw [deflation, sub_mulVec, vecMulVec_mulVec, h.dotProduct_self_eq_one, h.mulVec_eq_self,
    MulOpposite.op_one, one_smul, sub_self]

/-- **The eigenvalues of the deflation lie in `(-1, 1)`.** For a real symmetric matrix `A` with a
unit eigenvector `ψ` for a simple dominant eigenvalue `1`, every real eigenvector `v ≠ 0` of
`A - ψ ψᵀ`, `(A - ψ ψᵀ) v = μ v`, has `|μ| < 1`. -/
theorem abs_lt_one_of_mulVec_deflation (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) {μ : ℝ} {v : ι → ℝ}
    (hv : deflation A ψ *ᵥ v = μ • v) (hv0 : v ≠ 0) : |μ| < 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hsymm := (isHermitian_iff_isSymm.1 (isHermitian_deflation hA ψ)).eq
  -- `ψ ⬝ (Ã v) = (Ã ψ) ⬝ v = 0`, so `v ⊥ ψ` and `A v = μ v`.
  have horth : ψ ⬝ᵥ v = 0 := by
    have h1 : ψ ⬝ᵥ (deflation A ψ *ᵥ v) = (deflation A ψ *ᵥ ψ) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm]
    rw [h.deflation_mulVec_self, zero_dotProduct, hv, dotProduct_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hμ
  have hAv : A *ᵥ v = μ • v := by
    rw [← hv, deflation, sub_mulVec, vecMulVec_mulVec, horth, MulOpposite.op_zero, zero_smul,
      sub_zero]
  rcases h.eq_smul_or_abs_lt_one μ v hAv hv0 with ⟨c, rfl⟩ | hlt
  · rw [dotProduct_smul, h.dotProduct_self_eq_one, smul_eq_mul, mul_one] at horth
    subst horth
    exact absurd (zero_smul ℝ ψ) hv0
  · exact hlt

/-- The eigenvalues of the symmetric matrix `A - ψ ψᵀ`, as listed by
`Matrix.IsHermitian.eigenvalues`, lie in `(-1, 1)`. -/
theorem abs_eigenvalues_deflation_lt_one [DecidableEq ι] (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) (k : ι) :
    |(isHermitian_deflation hA ψ).eigenvalues k| < 1 := by
  refine h.abs_lt_one_of_mulVec_deflation hA
    ((isHermitian_deflation hA ψ).mulVec_eigenvectorBasis k) ?_
  intro h0
  have := dotProduct_orthonormalBasis (isHermitian_deflation hA ψ).eigenvectorBasis k k
  rw [h0, zero_dotProduct, ite_eq_left rfl] at this
  exact zero_ne_one this

/-- **The spectrum of the deflation lies in `(-1, 1)`.** -/
theorem spectrum_deflation_subset [DecidableEq ι]
    (hA : A.IsHermitian) (h : IsSimpleDominantUnitEigenvector A ψ) :
    spectrum ℝ (deflation A ψ) ⊆ Set.Ioo (-1) 1 := by
  rw [(isHermitian_deflation hA ψ).spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨k, rfl⟩
  exact abs_lt.1 (h.abs_eigenvalues_deflation_lt_one hA k)

omit [Fintype ι] in
private lemma iSup_nnNorm_lt_one [Finite ι] {f : ι → ℝ} (hf : ∀ k, |f k| < 1) :
    ⨆ k, (‖f k‖₊ : ENNReal) < 1 := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨k₀, -, hk₀⟩ := univ.exists_max_image (fun k => |f k|) univ_nonempty
  refine lt_of_le_of_lt (b := (‖f k₀‖₊ : ENNReal)) (iSup_le fun k => ?_) ?_
  · exact ENNReal.coe_le_coe.2 (by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
      exact hk₀ k (mem_univ k))
  · exact ENNReal.coe_lt_one_iff.2 (by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact hf k₀)

/-- **The spectral radius of the deflation is `< 1`**, over `ℝ`. -/
theorem spectralRadius_deflation_lt_one (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) : spectralRadius ℝ (deflation A ψ) < 1 := by
  classical
  rw [spectralRadius_eq_of_unital,
    (isHermitian_deflation hA ψ).spectrum_real_eq_range_eigenvalues, iSup_range]
  exact iSup_nnNorm_lt_one (h.abs_eigenvalues_deflation_lt_one hA)

/-- **The spectral radius of the deflation is `< 1`**, over `ℂ`: every complex eigenvalue of the
deflation `Ã = A - ψ ψᵀ`, viewed as a complex matrix, has modulus `< 1`. -/
theorem spectralRadius_map_ofReal_deflation_lt_one (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) :
    spectralRadius ℂ ((deflation A ψ).map ((↑) : ℝ → ℂ)) < 1 := by
  classical
  set B := deflation A ψ with hB
  have hBc : (B.map ((↑) : ℝ → ℂ)).IsHermitian :=
    (isHermitian_deflation hA ψ).map _ fun r => by simp
  have hev (k : ι) : |hBc.eigenvalues k| < 1 := by
    set v : ι → ℂ := ⇑(hBc.eigenvectorBasis k) with hv
    have hBv := hBc.mulVec_eigenvectorBasis k
    rw [← hv] at hBv
    have hre : B *ᵥ (fun x => (v x).re) = hBc.eigenvalues k • fun x => (v x).re := by
      funext x
      have := congrArg Complex.re (congrFun hBv x)
      simp only [mulVec, dotProduct, map_apply, Complex.re_sum, Complex.re_ofReal_mul,
        Pi.smul_apply, Complex.smul_re] at this
      simpa [mulVec, dotProduct] using this
    have him : B *ᵥ (fun x => (v x).im) = hBc.eigenvalues k • fun x => (v x).im := by
      funext x
      have := congrArg Complex.im (congrFun hBv x)
      simp only [mulVec, dotProduct, map_apply, Complex.im_sum, Complex.im_ofReal_mul,
        Pi.smul_apply, Complex.smul_im] at this
      simpa [mulVec, dotProduct] using this
    have hv0 : v ≠ 0 := by
      intro h0
      have := (hBc.eigenvectorBasis).norm_eq_one k
      rw [EuclideanSpace.norm_eq, ← hv, h0] at this
      simp at this
    by_cases hr : (fun x => (v x).re) = 0
    · refine h.abs_lt_one_of_mulVec_deflation hA him fun hi => hv0 (funext fun x => ?_)
      exact Complex.ext (congrFun hr x) (congrFun hi x)
    · exact h.abs_lt_one_of_mulVec_deflation hA hre hr
  rw [spectralRadius_eq_of_unital, hBc.spectrum_eq_image_range, iSup_image, iSup_range]
  refine lt_of_eq_of_lt (iSup_congr fun k => ?_) (iSup_nnNorm_lt_one hev)
  exact congrArg _ (Complex.nnNorm_real _)

/-- **`I - Ã` is invertible**: `1` is not an eigenvalue of the deflation `Ã = A - ψ ψᵀ`. -/
theorem isUnit_one_sub_deflation [DecidableEq ι]
    (hA : A.IsHermitian) (h : IsSimpleDominantUnitEigenvector A ψ) :
    IsUnit (1 - deflation A ψ).det := by
  rw [isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv0, hv⟩
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  have := h.abs_lt_one_of_mulVec_deflation hA (μ := 1) (by rw [one_smul]; exact hv.symm) hv0
  simp at this

/-- **The eigenbasis of `A` around `ψ`.** For a real symmetric matrix `A` with a unit eigenvector
`ψ` for a simple dominant eigenvalue `1`, and any orthonormal eigenbasis `(ψ_k)` of `A`,
`A ψ_k = λ_k ψ_k`, exactly one index `k₀` carries `ψ_{k₀} = ±ψ`; there `λ_{k₀} = 1`, and every
other eigenvalue satisfies `|λ_k| < 1`. -/
theorem exists_eigenbasis_index (hA : A.IsHermitian) (h : IsSimpleDominantUnitEigenvector A ψ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ev : ι → ℝ}
    (hb : ∀ k, A *ᵥ ⇑(b k) = ev k • ⇑(b k)) :
    ∃ k₀, ∃ s : ℝ, s * s = 1 ∧ ⇑(b k₀) = s • ψ ∧ ev k₀ = 1 ∧ ∀ k ≠ k₀, |ev k| < 1 := by
  classical
  have hAs := (isHermitian_iff_isSymm.1 hA).eq
  have hbb (k : ι) : ⇑(b k) ⬝ᵥ ⇑(b k) = 1 := by rw [dotProduct_orthonormalBasis, ite_eq_left rfl]
  have hb0 (k : ι) : ⇑(b k) ≠ 0 := fun h0 => by
    have := hbb k
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  -- Some basis vector is not orthogonal to `ψ`.
  obtain ⟨k₀, hk₀⟩ : ∃ k, ⇑(b k) ⬝ᵥ ψ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply h.ne_zero
    have : ψ = (∑ k, vecMulVec ⇑(b k) ⇑(b k)) *ᵥ ψ := by
      rw [sum_vecMulVec_orthonormalBasis, one_mulVec]
    rw [this, sum_mulVec]
    refine sum_eq_zero fun k _ => ?_
    rw [vecMulVec_mulVec, hall k, MulOpposite.op_zero, zero_smul]
  -- Its eigenvalue is `1`.
  have hev₀ : ev k₀ = 1 := by
    have e : ⇑(b k₀) ⬝ᵥ (A *ᵥ ψ) = (A *ᵥ ⇑(b k₀)) ⬝ᵥ ψ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAs]
    rw [h.mulVec_eq_self, hb, smul_dotProduct, smul_eq_mul] at e
    exact (mul_eq_right₀ hk₀).1 e.symm
  -- Its basis vector is `± ψ`.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ⇑(b k₀) = s • ψ := by
    rcases h.eq_smul_or_abs_lt_one 1 (b k₀) (by rw [hb, hev₀]) (hb0 k₀) with hc | hlt
    · exact hc
    · simp at hlt
  have hss : s * s = 1 := by
    have := hbb k₀
    rwa [hs, smul_dotProduct, dotProduct_smul, h.dotProduct_self_eq_one, smul_eq_mul,
      smul_eq_mul, mul_one] at this
  refine ⟨k₀, s, hss, hs, hev₀, fun k hk => ?_⟩
  rcases h.eq_smul_or_abs_lt_one (ev k) (b k) (hb k) (hb0 k) with ⟨c, hc⟩ | hlt
  · exfalso
    have horth := dotProduct_orthonormalBasis b k k₀
    rw [ite_eq_right hk, hc, hs, smul_dotProduct, dotProduct_smul, h.dotProduct_self_eq_one,
      smul_eq_mul, smul_eq_mul, mul_one] at horth
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 horth with h1 | h1
      · exact h1
      · rw [h1, zero_mul] at hss
        exact absurd hss zero_ne_one
    apply hb0 k
    rw [hc, hc0, zero_smul]
  · exact hlt

/-- **The deflation along an orthonormal eigenbasis of `A`.** With `ψ_{k₀} = s ψ` (`s = ±1`) as
in `exists_eigenbasis_index`, the deflation `A - ψ ψᵀ` maps `ψ_{k₀}` to `0` and every other
`ψ_k` to `λ_k ψ_k`. -/
theorem deflation_mulVec_eigenbasis [DecidableEq ι] (h : IsSimpleDominantUnitEigenvector A ψ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ev : ι → ℝ}
    (hb : ∀ k, A *ᵥ ⇑(b k) = ev k • ⇑(b k)) {k₀ : ι} {s : ℝ} (hss : s * s = 1)
    (hs : ⇑(b k₀) = s • ψ) (hev₀ : ev k₀ = 1) (k : ι) :
    deflation A ψ *ᵥ ⇑(b k) = (if k = k₀ then 0 else ev k) • ⇑(b k) := by
  have hψ : ψ = s • ⇑(b k₀) := by rw [hs, smul_smul, hss, one_smul]
  rw [deflation, sub_mulVec, vecMulVec_mulVec, hb]
  split_ifs with hk
  · subst hk
    rw [hev₀, one_smul, zero_smul, hs, dotProduct_smul, h.dotProduct_self_eq_one, smul_eq_mul,
      mul_one, op_smul_eq_smul, sub_self]
  · rw [hψ, smul_dotProduct, dotProduct_orthonormalBasis, ite_eq_right (Ne.symm hk), smul_zero,
      MulOpposite.op_zero, zero_smul, sub_zero]

/-- **The deflated Neumann series in spectral form.** Let `A` be a real symmetric matrix with a
unit eigenvector `ψ` for a simple dominant eigenvalue `1`, and let `(ψ_k)` be any orthonormal
eigenbasis of `A`, `A ψ_k = λ_k ψ_k`. Then some index `k₀` has `ψ_{k₀} = s ψ` with `s = ±1` and
`λ_{k₀} = 1`, every other eigenvalue has `|λ_k| < 1`, and for the deflation `Ã = A - ψ ψᵀ`

`∑_{t ≥ 1} Ã^t = ∑_{k ≠ k₀} (λ_k / (1 - λ_k)) ψ_k ψ_kᵀ = (I - Ã)⁻¹ - I`,

the series converging entrywise. -/
theorem exists_spectral_deflation [DecidableEq ι] (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    {ev : ι → ℝ} (hb : ∀ k, A *ᵥ ⇑(b k) = ev k • ⇑(b k)) :
    ∃ k₀, ∃ s : ℝ, s * s = 1 ∧ ⇑(b k₀) = s • ψ ∧ ev k₀ = 1 ∧ (∀ k ≠ k₀, |ev k| < 1) ∧
      HasSum (fun t : ℕ => deflation A ψ ^ (t + 1))
        (∑ k ∈ univ.erase k₀, (ev k / (1 - ev k)) • vecMulVec ⇑(b k) ⇑(b k)) ∧
      (1 - deflation A ψ)⁻¹ - 1 =
        ∑ k ∈ univ.erase k₀, (ev k / (1 - ev k)) • vecMulVec ⇑(b k) ⇑(b k) := by
  obtain ⟨k₀, s, hss, hs, hev₀, hlt⟩ := h.exists_eigenbasis_index hA b hb
  set μ : ι → ℝ := fun k => if k = k₀ then 0 else ev k with hμ
  have hdef : deflation A ψ = ∑ k, μ k • vecMulVec ⇑(b k) ⇑(b k) :=
    eq_sum_smul_vecMulVec_of_mulVec_eq b (h.deflation_mulVec_eigenbasis b hb hss hs hev₀)
  have hμ1 (k : ι) : |μ k| < 1 := by
    by_cases hk : k = k₀
    · simp [hμ, hk]
    · simpa [hμ, hk] using hlt k hk
  have hsum : ∑ k, (μ k / (1 - μ k)) • vecMulVec ⇑(b k) ⇑(b k) =
      ∑ k ∈ univ.erase k₀, (ev k / (1 - ev k)) • vecMulVec ⇑(b k) ⇑(b k) := by
    rw [← add_sum_erase univ _ (mem_univ k₀)]
    simp only [hμ, ite_eq_left rfl, zero_div, zero_smul, zero_add]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (ne_of_mem_erase hk)]
  refine ⟨k₀, s, hss, hs, hev₀, hlt, ?_, ?_⟩
  · rw [hdef, ← hsum]
    exact hasSum_pow_succ_sum_smul_vecMulVec b hμ1
  · rw [hdef, ← hsum]
    exact inv_one_sub_sum_smul_vecMulVec b fun k hk => by
      have := hμ1 k
      rw [hk, abs_one] at this
      exact lt_irrefl _ this

/-- **The deflated Neumann series converges to `(I - Ã)⁻¹ - I`.** For a real symmetric matrix `A`
with a unit eigenvector `ψ` for a simple dominant eigenvalue `1`, the powers of the deflation
`Ã = A - ψ ψᵀ` are summable and `∑_{t ≥ 1} Ã^t = (I - Ã)⁻¹ - I`, the series converging
entrywise. -/
theorem hasSum_pow_succ_deflation [DecidableEq ι] (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) :
    HasSum (fun t : ℕ => deflation A ψ ^ (t + 1)) ((1 - deflation A ψ)⁻¹ - 1) := by
  obtain ⟨k₀, s, -, -, -, -, hsum, hinv⟩ :=
    h.exists_spectral_deflation hA hA.eigenvectorBasis hA.mulVec_eigenvectorBasis
  rw [hinv]
  exact hsum

/-- `∑' t, Ã^(t+1) = (I - Ã)⁻¹ - I` for the deflation `Ã = A - ψ ψᵀ`. -/
theorem tsum_pow_succ_deflation [DecidableEq ι] (hA : A.IsHermitian)
    (h : IsSimpleDominantUnitEigenvector A ψ) :
    ∑' t : ℕ, deflation A ψ ^ (t + 1) = (1 - deflation A ψ)⁻¹ - 1 :=
  (h.hasSum_pow_succ_deflation hA).tsum_eq

end IsSimpleDominantUnitEigenvector

/-! ### Rows of a matrix that is diagonal along an orthonormal basis -/

/-- **Row distances along an orthonormal basis.** For an orthonormal basis `(ψ_k)` of
`EuclideanSpace ℝ ι`, a finite set `s` of indices and coefficients `c_k`, the rows of
`M = ∑_{k ∈ s} c_k ψ_k ψ_kᵀ` satisfy

`∑_z (M x z - M y z)² = ∑_{k ∈ s} (c_k (ψ_k(x) - ψ_k(y)))²`:

the Euclidean distance between rows `x` and `y` of `M` is the Euclidean distance between the
points `(c_k ψ_k(x))_{k ∈ s}` and `(c_k ψ_k(y))_{k ∈ s}`. -/
theorem sum_sq_sub_rows_sum_smul_vecMulVec
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (s : Finset ι) (c : ι → ℝ) (x y : ι) :
    ∑ z, ((∑ k ∈ s, c k • vecMulVec ⇑(b k) ⇑(b k)) x z -
        (∑ k ∈ s, c k • vecMulVec ⇑(b k) ⇑(b k)) y z) ^ 2 =
      ∑ k ∈ s, (c k * (b k x - b k y)) ^ 2 := by
  classical
  let d : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun k => if k ∈ s then c k * (b k x - b k y) else 0
  have hrow (z : ι) : (∑ k ∈ s, c k • vecMulVec ⇑(b k) ⇑(b k)) x z -
      (∑ k ∈ s, c k • vecMulVec ⇑(b k) ⇑(b k)) y z = b.repr.symm d z := by
    rw [← b.sum_repr_symm d, WithLp.ofLp_sum, Finset.sum_apply, Matrix.sum_apply,
      Matrix.sum_apply, ← sum_sub_distrib]
    simp only [d, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, WithLp.ofLp_smul,
      Pi.smul_apply, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
    exact sum_congr rfl fun k _ => by ring
  simp only [hrow]
  rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map,
    EuclideanSpace.real_norm_sq_eq]
  simp only [d, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_ite_mem, univ_inter]

end Matrix
