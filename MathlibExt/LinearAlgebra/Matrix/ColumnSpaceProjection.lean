/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Projections onto the column space of a spiked loading matrix

Let `Γ` be a real `m × k` matrix, `V` a symmetric `k × k` matrix and `S = Γ V Γᵀ`, a matrix of rank
at most `k` (in a factor model, the covariance `Cov(Γ w)` of `Γ w` for a latent vector `w` with
covariance `V`). If the `k`-th largest eigenvalue of `S` is at least `τ > 0` and its diagonal
entries are at most `M`, then the orthogonal projection `P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` onto the column space
of `Γ` satisfies `τ P_Γ ≤ S` in the Loewner order, so its entries are at most `M / τ` and it maps a
vector `b` to one of Euclidean norm at most `√(M / τ) ‖b‖₁`: sparse vectors have small projections
onto a dense, well-spread column space. This is the linear algebra behind the identification of
direct effects in a confounded generalized linear model (Du, Wasserman and Roeder,
Proposition 1).

## Main definitions

* `Matrix.colSpaceProj`: `P_A = A (Aᵀ A)⁻¹ Aᵀ`.
* `Matrix.sortedEigenvalue`: `λ_i(S)`, the `i`-th largest eigenvalue of a symmetric matrix.

## Main results

* `Matrix.isUnit_det_transpose_mul_self_of_le_sortedEigenvalue`: `λ_k(Γ V Γᵀ) > 0` forces `Γ` to
  have full column rank.
* `Matrix.mul_dotProduct_colSpaceProj_mulVec_le`: `τ P_Γ ≤ Γ V Γᵀ` in the Loewner order.
* `Matrix.abs_colSpaceProj_apply_le`: `|(P_Γ)_il| ≤ M / τ`.
* `Matrix.sqrt_sum_sq_colSpaceProj_mulVec_le`: `‖P_Γ b‖₂ ≤ √(M / τ) ‖b‖₁`.
* `Matrix.abs_colSpaceProj_mul_apply_le`: `|(P_Γ B)_iℓ| ≤ (M / τ) ‖B_ℓ‖₁`.
* `Matrix.sqrt_sum_sq_colSpaceProj_mul_le`, `Matrix.sqrt_sum_sq_colSpaceProj_mul_le_sqrt_card`:
  `‖P_Γ B‖_F ≤ √(M / τ) ‖B‖_(1,1)` and `‖P_Γ B‖_F ≤ √m (M / τ) ‖B‖_(1,1)`.
* `Matrix.sqrt_sum_sq_colSpaceProj_mul_le_of_forall_le`: `‖P_Γ B‖_F ≤ √(M d / τ) max_ℓ ‖B_ℓ‖₁`.
* `Matrix.colSpaceProj_eq_of_mul_mul_transpose_eq`: `P_Γ` is determined by `Γ V Γᵀ`.

## Implementation notes

Vectors are functions `m → ℝ` and norms are written out as sums. Only the symmetry of `V` is used,
not its positive semidefiniteness, and only an upper bound on the diagonal of `S`. Mathlib's
inverse of a singular matrix is `0`, so `colSpaceProj A = 0` when `Aᵀ A` is singular, and
`sortedEigenvalue` is `0` outside its range (both conventions are tested).

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A.
-/

@[expose] public section

namespace Matrix

open Finset

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- **Orthogonal projection onto the column space.** For a real `m × k` matrix `A`,
`P_A = A (Aᵀ A)⁻¹ Aᵀ`, the orthogonal projection of `ℝ^m` onto the column space of `A` when `A` has
full column rank (`Aᵀ A` invertible). When `Aᵀ A` is singular, Mathlib's inverse is `0` and so is
`P_A`; the results below assume, or derive, that `Aᵀ A` is invertible.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
notation of Section 1. -/
noncomputable def colSpaceProj (A : Matrix m k ℝ) : Matrix m m ℝ := A * (Aᵀ * A)⁻¹ * Aᵀ

/-- **Eigenvalues in decreasing order.** For a real symmetric `m × m` matrix `S` and
`1 ≤ i ≤ m`, `sortedEigenvalue S i = λ_i(S)`, the `i`-th largest eigenvalue of `S` counted with
multiplicity (`Matrix.IsHermitian.eigenvalues₀`, which lists the eigenvalues in decreasing
order). It is `0` for `i = 0`, for `i > m` and for a matrix that is not symmetric. So
`τ ≤ sortedEigenvalue S i` with `τ > 0` says that `S` is symmetric and has at least `i` eigenvalues,
counted with multiplicity, that are at least `τ` (`card_le_of_le_sortedEigenvalue`,
`le_sortedEigenvalue_of_le_card`). -/
noncomputable def sortedEigenvalue [DecidableEq m] (S : Matrix m m ℝ) (i : ℕ) : ℝ :=
  if h : S.IsHermitian ∧ 1 ≤ i ∧ i ≤ Fintype.card m then
    h.1.eigenvalues₀ ⟨i - 1, by omega⟩
  else 0

theorem colSpaceProj_transpose (A : Matrix m k ℝ) : (colSpaceProj A)ᵀ = colSpaceProj A := by
  simp [colSpaceProj, transpose_nonsing_inv, Matrix.mul_assoc]

theorem colSpaceProj_mul_cancel {A : Matrix m k ℝ} (hA : IsUnit (Aᵀ * A).det) :
    colSpaceProj A * A = A := by
  rw [colSpaceProj, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.mul_one]

theorem transpose_mul_colSpaceProj {A : Matrix m k ℝ} (hA : IsUnit (Aᵀ * A).det) :
    Aᵀ * colSpaceProj A = Aᵀ := by
  have h := congrArg transpose (colSpaceProj_mul_cancel hA)
  rwa [transpose_mul, colSpaceProj_transpose] at h

theorem colSpaceProj_mul_self {A : Matrix m k ℝ} (hA : IsUnit (Aᵀ * A).det) :
    colSpaceProj A * colSpaceProj A = colSpaceProj A := by
  have h : colSpaceProj A * colSpaceProj A = A * (Aᵀ * A)⁻¹ * (Aᵀ * colSpaceProj A) := by
    simp only [colSpaceProj, Matrix.mul_assoc]
  rw [h, transpose_mul_colSpaceProj hA, colSpaceProj]

omit [Fintype m] in
private theorem transpose_eq_of_isHermitian {S : Matrix m m ℝ} (hS : S.IsHermitian) :
    Sᵀ = S := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.eq

omit [DecidableEq k] in
private theorem mulVec_dotProduct' (A : Matrix m k ℝ) (v : k → ℝ) (w : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

private theorem sum_sq_eigenvector [DecidableEq m] {S : Matrix m m ℝ} (hS : S.IsHermitian)
    (y : m → ℝ) :
    ∑ j, (⇑(hS.eigenvectorBasis j) ⬝ᵥ y) ^ 2 = y ⬝ᵥ y := by
  have h := hS.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [sq, dotProduct_comm]

private theorem eigenvector_dotProduct_mulVec [DecidableEq m] {S : Matrix m m ℝ}
    (hS : S.IsHermitian) (j : m) (y : m → ℝ) :
    ⇑(hS.eigenvectorBasis j) ⬝ᵥ (S *ᵥ y) =
      hS.eigenvalues j * (⇑(hS.eigenvectorBasis j) ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_eq_of_isHermitian hS,
    hS.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]

private theorem dotProduct_mulVec_eq_sum [DecidableEq m] {S : Matrix m m ℝ}
    (hS : S.IsHermitian) (y : m → ℝ) :
    y ⬝ᵥ (S *ᵥ y) = ∑ j, hS.eigenvalues j * (⇑(hS.eigenvectorBasis j) ⬝ᵥ y) ^ 2 := by
  have h := hS.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 (S *ᵥ y))
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm y, ← h]
  refine sum_congr rfl fun j _ => ?_
  change (⇑(hS.eigenvectorBasis j) ⬝ᵥ y) * ((S *ᵥ y) ⬝ᵥ ⇑(hS.eigenvectorBasis j)) = _
  rw [dotProduct_comm (S *ᵥ y), eigenvector_dotProduct_mulVec]
  ring

/-- **Counting the eigenvalues above a sorted eigenvalue.** If `S` is symmetric and
`0 < τ ≤ λ_i(S)`, then at least `i` eigenvalues of `S`, counted with multiplicity, are at least
`τ`. -/
theorem card_le_of_le_sortedEigenvalue [DecidableEq m] {S : Matrix m m ℝ} (hS : S.IsHermitian)
    {τ : ℝ} (hτ : 0 < τ) {i : ℕ} (h : τ ≤ sortedEigenvalue S i) :
    i ≤ Fintype.card {j // τ ≤ hS.eigenvalues j} := by
  unfold sortedEigenvalue at h
  split_ifs at h with hc
  · have hi2 := hc.2.2
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    let g : Fin i → {j // τ ≤ hS.eigenvalues j} := fun b =>
      ⟨e (Fin.castLE hi2 b), by
        change τ ≤ hS.eigenvalues₀ (e.symm (e (Fin.castLE hi2 b)))
        rw [Equiv.symm_apply_apply]
        refine h.trans (hS.eigenvalues₀_antitone ?_)
        change (b : ℕ) ≤ i - 1
        omega⟩
    have hg : Function.Injective g := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Fin.castLE_injective hi2 (e.injective this)
    simpa using Fintype.card_le_of_injective g hg
  · exact absurd h (not_le.mpr hτ)

/-- **Lower bounds on sorted eigenvalues by counting.** If `S` is symmetric, `i ≥ 1` and at least
`i` eigenvalues of `S`, counted with multiplicity, are at least `τ`, then `τ ≤ λ_i(S)`. -/
theorem le_sortedEigenvalue_of_le_card [DecidableEq m] {S : Matrix m m ℝ} (hS : S.IsHermitian)
    {τ : ℝ} {i : ℕ} (hi : 1 ≤ i) (h : i ≤ Fintype.card {j // τ ≤ hS.eigenvalues j}) :
    τ ≤ sortedEigenvalue S i := by
  have hi' : i ≤ Fintype.card m := h.trans (Fintype.card_subtype_le _)
  have hc : S.IsHermitian ∧ 1 ≤ i ∧ i ≤ Fintype.card m := ⟨hS, hi, hi'⟩
  unfold sortedEigenvalue
  split_ifs
  by_contra hlt
  push Not at hlt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let g : {j // τ ≤ hS.eigenvalues j} → Fin (i - 1) := fun j =>
    ⟨(e.symm j.1 : ℕ), by
      by_contra hge
      push Not at hge
      have hj : τ ≤ hS.eigenvalues₀ (e.symm j.1) := j.2
      have hmono : hS.eigenvalues₀ (e.symm j.1) ≤ hc.1.eigenvalues₀ ⟨i - 1, by omega⟩ :=
        hS.eigenvalues₀_antitone (show (⟨i - 1, by omega⟩ : Fin (Fintype.card m)) ≤ e.symm j.1
          from hge)
      linarith⟩
  have hg : Function.Injective g := by
    intro a b hab
    have h' := congrArg Fin.val hab
    exact Subtype.ext (e.symm.injective (Fin.ext h'))
  have := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at this
  omega

/-- **An eigenvalue is at most the largest eigenvalue.** If `S` is symmetric and `S v = t v` for a
nonzero vector `v`, then `t ≤ λ_1(S)`. -/
theorem le_sortedEigenvalue_one_of_mulVec_eq_smul [DecidableEq m] {S : Matrix m m ℝ}
    (hS : S.IsHermitian) {v : m → ℝ} (hv : v ≠ 0) {t : ℝ} (h : S *ᵥ v = t • v) :
    t ≤ sortedEigenvalue S 1 := by
  have hmem : t ∈ spectrum ℝ S := by
    rw [spectrum.mem_iff]
    intro hu
    apply hv
    have h0 : (algebraMap ℝ (Matrix m m ℝ) t - S) *ᵥ v = 0 := by
      rw [sub_mulVec, h, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
    obtain ⟨u, hu⟩ := hu
    calc v = (↑u⁻¹ * ↑u : Matrix m m ℝ) *ᵥ v := by rw [Units.inv_mul, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hu, h0, mulVec_zero]
  rw [hS.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨j, hj⟩ := hmem
  refine le_sortedEigenvalue_of_le_card hS le_rfl ?_
  exact Fintype.card_pos_iff.mpr ⟨⟨j, hj.ge⟩⟩

omit [Fintype m] [DecidableEq k] in
private theorem isHermitian_spiked {Γ : Matrix m k ℝ} {V : Matrix k k ℝ}
    (hV : V.IsHermitian) : (Γ * V * Γᵀ).IsHermitian := by
  simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_mul_conjTranspose Γ hV

omit [DecidableEq k] in
private theorem spiked_facts [DecidableEq m] {Γ : Matrix m k ℝ} {V : Matrix k k ℝ}
    (hS : (Γ * V * Γᵀ).IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) :
    Γ.rank = Fintype.card k ∧ (Γ * V * Γᵀ).rank = Fintype.card k ∧
      ∀ j, hS.eigenvalues j ≠ 0 → τ ≤ hS.eigenvalues j := by
  have hcount := card_le_of_le_sortedEigenvalue hS hτ hsp
  have hrank := hS.rank_eq_card_non_zero_eigs
  have hSΓ : (Γ * V * Γᵀ).rank ≤ Γ.rank := by
    rw [Matrix.mul_assoc]
    exact rank_mul_le_left _ _
  have hΓ : Γ.rank ≤ Fintype.card k := rank_le_card_width Γ
  set A := univ.filter (fun j => τ ≤ hS.eigenvalues j) with hA
  set Z := univ.filter (fun j => hS.eigenvalues j ≠ 0) with hZ
  have hAZ : A ⊆ Z := fun j hj => by
    simp only [hA, hZ, mem_filter, mem_univ, true_and] at hj ⊢
    exact (hτ.trans_le hj).ne'
  have hcA : Fintype.card {j // τ ≤ hS.eigenvalues j} = A.card := Fintype.card_subtype _
  have hcZ : Fintype.card {j // hS.eigenvalues j ≠ 0} = Z.card := Fintype.card_subtype _
  have hAZc := Finset.card_le_card hAZ
  have hEq : A = Z := Finset.eq_of_subset_of_card_le hAZ (by omega)
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have hjZ : j ∈ Z := by simp [hZ, hj]
  rw [← hEq] at hjZ
  simpa [hA] using hjZ

omit [DecidableEq k] in
private theorem range_spiked_eq [DecidableEq m] {Γ : Matrix m k ℝ} {V : Matrix k k ℝ}
    (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) :
    LinearMap.range (Γ * V * Γᵀ).mulVecLin = LinearMap.range Γ.mulVecLin := by
  obtain ⟨hΓr, hSr, -⟩ := spiked_facts (isHermitian_spiked hV) hτ hsp
  have hle : LinearMap.range (Γ * V * Γᵀ).mulVecLin ≤ LinearMap.range Γ.mulVecLin := by
    rw [Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  change (Γ * V * Γᵀ).rank = Γ.rank
  omega

omit [DecidableEq k] in
/-- **Rayleigh bound on the column space.** For a real `m × k` loading matrix `Γ`, a symmetric
`k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of
columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `S` has quadratic
form at least `τ ‖y‖²` on the column space of `Γ`: `τ ‖Γ c‖² ≤ (Γ c)ᵀ S (Γ c)` for every `c ∈ ℝ^k`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem mul_dotProduct_self_le_of_le_sortedEigenvalue [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) (c : k → ℝ) :
    τ * ((Γ *ᵥ c) ⬝ᵥ (Γ *ᵥ c)) ≤ (Γ *ᵥ c) ⬝ᵥ ((Γ * V * Γᵀ) *ᵥ (Γ *ᵥ c)) := by
  have hS := isHermitian_spiked (Γ := Γ) hV
  obtain ⟨-, -, hev⟩ := spiked_facts hS hτ hsp
  have hy : Γ *ᵥ c ∈ LinearMap.range (Γ * V * Γᵀ).mulVecLin := by
    rw [range_spiked_eq hV hτ hsp]
    exact ⟨c, rfl⟩
  obtain ⟨z, hz⟩ := hy
  rw [dotProduct_mulVec_eq_sum hS, ← sum_sq_eigenvector hS (Γ *ᵥ c), mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h0 : hS.eigenvalues j = 0
  · have hj : ⇑(hS.eigenvectorBasis j) ⬝ᵥ (Γ *ᵥ c) = 0 := by
      rw [← hz, mulVecLin_apply, eigenvector_dotProduct_mulVec, h0, zero_mul]
    simp [hj]
  · exact mul_le_mul_of_nonneg_right (hev j h0) (sq_nonneg _)

/-- **The loading matrix has full column rank.** For a real `m × k` loading matrix `Γ`, a symmetric
`k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of
columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `Γᵀ Γ` is
invertible: `Γ` has full column rank.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem isUnit_det_transpose_mul_self_of_le_sortedEigenvalue [DecidableEq m]
    {Γ : Matrix m k ℝ} {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) :
    IsUnit (Γᵀ * Γ).det := by
  obtain ⟨hΓr, -, -⟩ := spiked_facts (isHermitian_spiked hV) hτ hsp
  rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card, rank_transpose_mul_self, hΓr]

/-- **Loewner bound for the projection.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k`
matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of
`Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `τ P_Γ ≤ S` in the Loewner
order: `τ vᵀ P_Γ v ≤ vᵀ S v` for every `v ∈ ℝ^m`, with `P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` (`colSpaceProj`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem mul_dotProduct_colSpaceProj_mulVec_le [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) (v : m → ℝ) :
    τ * (v ⬝ᵥ (colSpaceProj Γ *ᵥ v)) ≤ v ⬝ᵥ ((Γ * V * Γᵀ) *ᵥ v) := by
  have hdet := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue hV hτ hsp
  set P := colSpaceProj Γ with hPdef
  have hPt : Pᵀ = P := colSpaceProj_transpose Γ
  have hPP : P * P = P := colSpaceProj_mul_self hdet
  have hPΓ : P * Γ = Γ := colSpaceProj_mul_cancel hdet
  have hΓP : Γᵀ * P = Γᵀ := transpose_mul_colSpaceProj hdet
  have hPv : P *ᵥ v = Γ *ᵥ (((Γᵀ * Γ)⁻¹ * Γᵀ) *ᵥ v) := by
    rw [mulVec_mulVec, hPdef, colSpaceProj, Matrix.mul_assoc]
  have h1 : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [mulVec_dotProduct', mulVec_mulVec, hPt, hPP]
  have h2 : v ⬝ᵥ ((Γ * V * Γᵀ) *ᵥ v) = (P *ᵥ v) ⬝ᵥ ((Γ * V * Γᵀ) *ᵥ (P *ᵥ v)) := by
    rw [mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec, hPt,
      show P * (Γ * V * Γᵀ) * P = (P * Γ) * V * (Γᵀ * P) by simp only [Matrix.mul_assoc],
      hPΓ, hΓP]
  rw [h1, h2, hPv]
  exact mul_dotProduct_self_le_of_le_sortedEigenvalue hV hτ hsp _

/-- **Diagonal of the projection.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k`
matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of
`Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`). Then `τ (P_Γ)_ii ≤ S_ii` for every
`i`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem mul_colSpaceProj_apply_self_le [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) (i : m) :
    τ * colSpaceProj Γ i i ≤ (Γ * V * Γᵀ) i i := by
  simpa [mulVec_single_one] using mul_dotProduct_colSpaceProj_mulVec_le hV hτ hsp (Pi.single i 1)

private theorem colSpaceProj_apply_comm {A : Matrix m k ℝ} (a b : m) :
    colSpaceProj A a b = colSpaceProj A b a := by
  rw [← transpose_apply (colSpaceProj A) b a, colSpaceProj_transpose]

private theorem colSpaceProj_apply_eq_sum {A : Matrix m k ℝ} (hA : IsUnit (Aᵀ * A).det)
    (a b : m) : colSpaceProj A a b = ∑ t, colSpaceProj A t a * colSpaceProj A t b := by
  conv_lhs => rw [← colSpaceProj_mul_self hA, Matrix.mul_apply]
  exact sum_congr rfl fun t _ => by rw [colSpaceProj_apply_comm a t]

/-- **Entries of the projection.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k` matrix
`V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of `Γ` and
`λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that every diagonal entry of `S` is at
most `M`. Then every entry of `P_Γ` satisfies `|(P_Γ)_il| ≤ M / τ`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem abs_colSpaceProj_apply_le [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (i l : m) :
    |colSpaceProj Γ i l| ≤ M / τ := by
  have hdet := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue hV hτ hsp
  set P := colSpaceProj Γ with hPdef
  have hdiag : ∀ j, P j j = ∑ t, P t j ^ 2 := fun j => by
    rw [hPdef, colSpaceProj_apply_eq_sum hdet j j]
    simp only [sq]
  have hjj : ∀ j, 0 ≤ P j j := fun j => by
    rw [hdiag j]
    exact sum_nonneg fun t _ => sq_nonneg _
  have hle : ∀ j, P j j ≤ M / τ := fun j => by
    rw [le_div_iff₀ hτ, mul_comm]
    exact (mul_colSpaceProj_apply_self_le hV hτ hsp j).trans (hM j)
  have hM0 : 0 ≤ M / τ := (hjj i).trans (hle i)
  have hcs : P i l ^ 2 ≤ P i i * P l l := by
    rw [hPdef, colSpaceProj_apply_eq_sum hdet i l, ← hPdef, hdiag i, hdiag l]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hsq : P i l ^ 2 ≤ (M / τ) ^ 2 :=
    hcs.trans (by rw [sq]; exact mul_le_mul (hle i) (hle l) (hjj l) hM0)
  calc |P i l| ≤ |M / τ| := sq_le_sq.mp hsq
    _ = M / τ := abs_of_nonneg hM0

/-- **Squared ℓ²–ℓ¹ projection bound.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k`
matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of
`Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that every diagonal entry of
`S` is at most `M`. Then `‖P_Γ b‖₂² ≤ (M / τ) ‖b‖₁²` for every `b ∈ ℝ^m`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem sum_sq_colSpaceProj_mulVec_le [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (b : m → ℝ) :
    ∑ i, (colSpaceProj Γ *ᵥ b) i ^ 2 ≤ M / τ * (∑ i, |b i|) ^ 2 := by
  have hdet := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue hV hτ hsp
  set P := colSpaceProj Γ with hPdef
  have hq : ∑ i, (P *ᵥ b) i ^ 2 = b ⬝ᵥ (P *ᵥ b) := by
    have h : (P *ᵥ b) ⬝ᵥ (P *ᵥ b) = b ⬝ᵥ (P *ᵥ b) := by
      rw [mulVec_dotProduct', mulVec_mulVec, hPdef, colSpaceProj_transpose,
        colSpaceProj_mul_self hdet]
    rw [← h, dotProduct]
    simp only [sq]
  rw [hq]
  calc b ⬝ᵥ (P *ᵥ b) = ∑ i, ∑ l, b i * (P i l * b l) := by
        simp only [dotProduct, mulVec, mul_sum]
    _ ≤ ∑ i, ∑ l, M / τ * (|b i| * |b l|) := by
        refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
        calc b i * (P i l * b l) ≤ |b i * (P i l * b l)| := le_abs_self _
          _ = |P i l| * (|b i| * |b l|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ M / τ * (|b i| * |b l|) :=
            mul_le_mul_of_nonneg_right (abs_colSpaceProj_apply_le hV hτ hsp hM i l)
              (by positivity)
    _ = M / τ * (∑ i, |b i|) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]

/-- **ℓ²–ℓ¹ projection bound.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k` matrix
`V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of `Γ` and
`λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that every diagonal entry of `S` is at
most `M`. Then a vector's projection onto the column space of `Γ` is small when the vector has small
`ℓ¹` norm: `‖P_Γ b‖₂ ≤ √(M / τ) ‖b‖₁` for every `b ∈ ℝ^m`. The bound is attained, for instance by
`b = e₁` with `Γ` a constant column.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1. -/
theorem sqrt_sum_sq_colSpaceProj_mulVec_le [DecidableEq m] {Γ : Matrix m k ℝ}
    {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (b : m → ℝ) :
    √(∑ i, (colSpaceProj Γ *ᵥ b) i ^ 2) ≤ √(M / τ) * ∑ i, |b i| := by
  calc √(∑ i, (colSpaceProj Γ *ᵥ b) i ^ 2) ≤ √(M / τ * (∑ i, |b i|) ^ 2) :=
        Real.sqrt_le_sqrt (sum_sq_colSpaceProj_mulVec_le hV hτ hsp hM b)
    _ = √(M / τ) * ∑ i, |b i| := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sum_nonneg fun i _ => abs_nonneg _)]

/-- **Entries of the projected coefficient matrix.** For a real `m × k` loading matrix `Γ`, a
symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. Then for every `m × d` matrix `B`,
`|(P_Γ B)_iℓ| ≤ (M / τ) ‖B_ℓ‖₁`, where `B_ℓ` is the `ℓ`-th column of `B`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix A, proof of Proposition 1, display (A.1).
-/
theorem abs_colSpaceProj_mul_apply_le [DecidableEq m] {d : Type*}
    {Γ : Matrix m k ℝ} {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (B : Matrix m d ℝ) (i : m) (j : d) :
    |(colSpaceProj Γ * B) i j| ≤ M / τ * ∑ l, |B l j| := by
  rw [Matrix.mul_apply, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_colSpaceProj_apply_le hV hτ hsp hM i l) (abs_nonneg _)

/-- **Frobenius bound for the projected coefficient matrix.** For a real `m × k` loading matrix `Γ`,
a symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. Then for every `m × d` matrix `B`,
`‖P_Γ B‖_F ≤ √(M / τ) ‖B‖_(1,1)`, where `‖B‖_(1,1) = ∑_(i,ℓ) |B_iℓ|`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A. -/
theorem sqrt_sum_sq_colSpaceProj_mul_le [DecidableEq m] {d : Type*} [Fintype d]
    {Γ : Matrix m k ℝ} {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (B : Matrix m d ℝ) :
    √(∑ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2) ≤ √(M / τ) * ∑ i, ∑ j, |B i j| := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · simp
  have hM0 : 0 ≤ M / τ :=
    (abs_nonneg _).trans (abs_colSpaceProj_apply_le hV hτ hsp hM i₀ i₀)
  have hcol : ∀ j, ∑ i, (colSpaceProj Γ * B) i j ^ 2 ≤ M / τ * (∑ i, |B i j|) ^ 2 := fun j =>
    sum_sq_colSpaceProj_mulVec_le hV hτ hsp hM (fun l => B l j)
  calc √(∑ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2)
        = √(∑ j, ∑ i, (colSpaceProj Γ * B) i j ^ 2) := by rw [sum_comm]
    _ ≤ √(∑ j, M / τ * (∑ i, |B i j|) ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun j _ => hcol j)
    _ ≤ √(M / τ * (∑ j, ∑ i, |B i j|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_sq_le_sq_sum_of_nonneg fun j _ => sum_nonneg fun i _ => abs_nonneg _) hM0
    _ = √(M / τ) * ∑ i, ∑ j, |B i j| := by
        rw [Real.sqrt_mul' _ (sq_nonneg _),
          Real.sqrt_sq (sum_nonneg fun j _ => sum_nonneg fun i _ => abs_nonneg _), sum_comm]

/-- **Frobenius bound by the largest column norm.** For a real `m × k` loading matrix `Γ`, a
symmetric `k × k` matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the
number of columns of `Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that
every diagonal entry of `S` is at most `M`. If every column `B_ℓ` of an `m × d` matrix `B` has
`‖B_ℓ‖₁ ≤ β`, then `‖P_Γ B‖_F ≤ √(M d / τ) β`; so `‖P_Γ B‖_F ≤ √(M d / τ) max_ℓ ‖B_ℓ‖₁`, which tends
to `0` when `max_ℓ ‖B_ℓ‖₁ = o(√τ)` for fixed `d` and `M`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A. -/
theorem sqrt_sum_sq_colSpaceProj_mul_le_of_forall_le [DecidableEq m] {d : Type*} [Fintype d]
    {Γ : Matrix m k ℝ} {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (B : Matrix m d ℝ) {β : ℝ} (hβ : ∀ ℓ, ∑ i, |B i ℓ| ≤ β) :
    √(∑ i, ∑ ℓ, (colSpaceProj Γ * B) i ℓ ^ 2) ≤ √(M * Fintype.card d / τ) * β := by
  rcases isEmpty_or_nonempty d with hd | ⟨⟨ℓ₀⟩⟩
  · simp
  have hβ0 : 0 ≤ β := (sum_nonneg fun i _ => abs_nonneg (B i ℓ₀)).trans (hβ ℓ₀)
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · simpa using mul_nonneg (Real.sqrt_nonneg (M * Fintype.card d / τ)) hβ0
  have hM0 : 0 ≤ M / τ :=
    (abs_nonneg _).trans (abs_colSpaceProj_apply_le hV hτ hsp hM i₀ i₀)
  have hcol : ∀ ℓ, ∑ i, (colSpaceProj Γ * B) i ℓ ^ 2 ≤ M / τ * β ^ 2 := fun ℓ =>
    (sum_sq_colSpaceProj_mulVec_le hV hτ hsp hM (fun l => B l ℓ)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun i _ => abs_nonneg _) (hβ ℓ) 2) hM0)
  calc √(∑ i, ∑ ℓ, (colSpaceProj Γ * B) i ℓ ^ 2)
        = √(∑ ℓ, ∑ i, (colSpaceProj Γ * B) i ℓ ^ 2) := by rw [sum_comm]
    _ ≤ √(∑ _ℓ : d, M / τ * β ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun ℓ _ => hcol ℓ)
    _ = √(M * Fintype.card d / τ) * β := by
        rw [sum_const, card_univ, nsmul_eq_mul,
          show (Fintype.card d : ℝ) * (M / τ * β ^ 2) = M * Fintype.card d / τ * β ^ 2 by ring,
          Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hβ0]

/-- **Frobenius bound of Proposition 1.** For a real `m × k` loading matrix `Γ`, a symmetric `k × k`
matrix `V` and `S = Γ V Γᵀ`, suppose that `λ_k(S) ≥ τ > 0`, where `k` is the number of columns of
`Γ` and `λ_k` the `k`-th largest eigenvalue (`sortedEigenvalue`), and that every diagonal entry of
`S` is at most `M`. Then for every `m × d` matrix `B`, `‖P_Γ B‖_F ≤ √m (M / τ) ‖B‖_(1,1)`, the bound
`‖P_Γ B‖_F ≲ √p ‖B‖_(1,1) / τ_p` of Proposition 1 with its constant.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 2.1, Proposition 1, and Appendix A. -/
theorem sqrt_sum_sq_colSpaceProj_mul_le_sqrt_card [DecidableEq m] {d : Type*} [Fintype d]
    {Γ : Matrix m k ℝ} {V : Matrix k k ℝ} (hV : V.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hsp : τ ≤ sortedEigenvalue (Γ * V * Γᵀ) (Fintype.card k)) {M : ℝ}
    (hM : ∀ j, (Γ * V * Γᵀ) j j ≤ M) (B : Matrix m d ℝ) :
    √(∑ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2) ≤
      √(Fintype.card m) * (M / τ) * ∑ i, ∑ j, |B i j| := by
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i₀⟩⟩
  · simp
  have hM0 : 0 ≤ M / τ :=
    (abs_nonneg _).trans (abs_colSpaceProj_apply_le hV hτ hsp hM i₀ i₀)
  set s := ∑ i, ∑ j, |B i j|
  have hs : 0 ≤ s := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  have hrow : ∀ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2 ≤ (M / τ * s) ^ 2 := fun i => by
    calc ∑ j, (colSpaceProj Γ * B) i j ^ 2 ≤ ∑ j, (M / τ * ∑ l, |B l j|) ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_colSpaceProj_mul_apply_le hV hτ hsp hM B i j) 2
      _ ≤ (∑ j, M / τ * ∑ l, |B l j|) ^ 2 :=
          sum_sq_le_sq_sum_of_nonneg fun j _ =>
            mul_nonneg hM0 (sum_nonneg fun l _ => abs_nonneg _)
      _ = (M / τ * s) ^ 2 := by rw [← mul_sum, sum_comm]
  calc √(∑ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2) ≤ √(Fintype.card m * (M / τ * s) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc ∑ i, ∑ j, (colSpaceProj Γ * B) i j ^ 2 ≤ ∑ _i : m, (M / τ * s) ^ 2 :=
              sum_le_sum fun i _ => hrow i
          _ = Fintype.card m * (M / τ * s) ^ 2 := by simp
    _ = √(Fintype.card m) * (M / τ) * s := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hM0 hs), mul_assoc]

/-- **The projection is determined by the spiked matrix.** Let `V₁` and `V₂` be symmetric and
`Γ₁ V₁ Γ₁ᵀ = Γ₂ V₂ Γ₂ᵀ = S` with `λ_k(S) > 0`, where `k` is the number of columns of `Γ₁` and
`Γ₂`. Then `P_Γ₁ = P_Γ₂`: the projection onto the column space of the loadings is a function of
the spiked matrix `S` (both are the projection onto its column space).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Appendix A, proof of Proposition 1. -/
theorem colSpaceProj_eq_of_mul_mul_transpose_eq [DecidableEq m] {Γ₁ Γ₂ : Matrix m k ℝ}
    {V₁ V₂ : Matrix k k ℝ} (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    (hS : Γ₁ * V₁ * Γ₁ᵀ = Γ₂ * V₂ * Γ₂ᵀ)
    (hsp : 0 < sortedEigenvalue (Γ₁ * V₁ * Γ₁ᵀ) (Fintype.card k)) :
    colSpaceProj Γ₁ = colSpaceProj Γ₂ := by
  have hsp₂ : 0 < sortedEigenvalue (Γ₂ * V₂ * Γ₂ᵀ) (Fintype.card k) := hS ▸ hsp
  have hd₁ := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue hV₁ hsp le_rfl
  have hd₂ := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue hV₂ hsp₂ le_rfl
  have hr : LinearMap.range Γ₁.mulVecLin = LinearMap.range Γ₂.mulVecLin := by
    rw [← range_spiked_eq hV₁ hsp le_rfl, ← range_spiked_eq hV₂ hsp₂ le_rfl, hS]
  -- each projection fixes the other's loading matrix
  have hfix : ∀ {A B : Matrix m k ℝ}, IsUnit (Aᵀ * A).det →
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin → colSpaceProj A * B = B := by
    intro A B hA hBA
    ext i j
    obtain ⟨c, hc⟩ := hBA ⟨Pi.single j 1, rfl⟩
    have hc' : A *ᵥ c = B *ᵥ Pi.single j 1 := hc
    calc (colSpaceProj A * B) i j = ((colSpaceProj A * B) *ᵥ Pi.single j 1) i := by
          simp
      _ = (colSpaceProj A *ᵥ (A *ᵥ c)) i := by rw [← mulVec_mulVec, hc']
      _ = (A *ᵥ c) i := by rw [mulVec_mulVec, colSpaceProj_mul_cancel hA]
      _ = B i j := by rw [hc']; simp
  have h12 : colSpaceProj Γ₁ * colSpaceProj Γ₂ = colSpaceProj Γ₂ := by
    calc colSpaceProj Γ₁ * colSpaceProj Γ₂ =
          (colSpaceProj Γ₁ * Γ₂) * (Γ₂ᵀ * Γ₂)⁻¹ * Γ₂ᵀ := by
          rw [show colSpaceProj Γ₂ = Γ₂ * (Γ₂ᵀ * Γ₂)⁻¹ * Γ₂ᵀ from rfl]
          simp only [Matrix.mul_assoc]
      _ = colSpaceProj Γ₂ := by rw [hfix hd₁ hr.ge]; rfl
  have h21 : colSpaceProj Γ₂ * colSpaceProj Γ₁ = colSpaceProj Γ₁ := by
    calc colSpaceProj Γ₂ * colSpaceProj Γ₁ =
          (colSpaceProj Γ₂ * Γ₁) * (Γ₁ᵀ * Γ₁)⁻¹ * Γ₁ᵀ := by
          rw [show colSpaceProj Γ₁ = Γ₁ * (Γ₁ᵀ * Γ₁)⁻¹ * Γ₁ᵀ from rfl]
          simp only [Matrix.mul_assoc]
      _ = colSpaceProj Γ₁ := by rw [hfix hd₂ hr.le]; rfl
  calc colSpaceProj Γ₁ = (colSpaceProj Γ₂ * colSpaceProj Γ₁)ᵀ := by
        rw [h21, colSpaceProj_transpose]
    _ = colSpaceProj Γ₁ * colSpaceProj Γ₂ := by
        rw [transpose_mul, colSpaceProj_transpose, colSpaceProj_transpose]
    _ = colSpaceProj Γ₂ := h12

end Matrix
