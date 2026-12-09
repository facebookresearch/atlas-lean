/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Wirtinger's inequality (determinant form)

Let `V` be a real inner product space, `I : V →ₗᵢ[ℝ] V` a linear isometry and `e : ι → V` an
orthonormal family spanning a subspace `W`. Consider the matrix `A = (⟪I eᵢ, eⱼ⟫)ᵢⱼ`. We prove:

* `Orthonormal.abs_det_inner_map_apply_le_one` and `Orthonormal.det_inner_map_apply_le_one`:
  `|det A| ≤ 1`, hence `det A ≤ 1`, for every linear isometry `I`;
* `Orthonormal.det_inner_map_apply_eq_one_iff`: if moreover `I (I v) = -v` (an *orthogonal
  complex structure*), then `det A = 1` if and only if `I eᵢ ∈ W` for every `i`, that is, `W` is a
  complex subspace; `Orthonormal.det_inner_map_apply_eq_one_iff_map_le` states this as
  `W.map I ≤ W`.

For an orthogonal complex structure, `A` is the matrix of the fundamental form
`ω (v, w) = ⟪I v, w⟫` on `W`, and this is the squared (Pfaffian) form of Wirtinger's inequality:
for `dim W = 2 m`, the restriction `ωᵐ|_W` equals `m! · Pf(A) · vol_W` with `Pf(A)² = det A`, so
the statement says `|ωᵐ|_W| ≤ m! · vol_W`, with equality exactly for complex subspaces. The
condition `I² = -1` is what makes `A` this matrix and what the equality case needs; the bound
itself holds for any linear isometry. The Pfaffian and the unsquared statement are not formalised
here.

The proof: `A Aᵀ` is the Gram matrix `G` of the orthogonal projections onto `W` of the `I eᵢ`
(Parseval in `e`); since `I` is an isometry and projections shorten vectors, `0 ≤ G ≤ 1`, so
`(det A)² = det G ≤ 1`, that is, `|det A| ≤ 1`. Equality forces `G = 1`, so each `I eᵢ` lies in
`W`. Conversely, if `I` preserves `W` then `A Aᵀ = 1`, and `A` is skew when `I² = -1`, so the
hermitian matrix `i A` squares to `1`; its eigenvalues are `±1` with sum `tr (i A) = 0`, which
fixes the sign `det A = 1`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Exercise 1.2.9
  (in the squared form).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} {e : ι → V}

namespace WirtingerDeterminant

/-- An isometry `I` with `I ∘ I = -1` is skew-adjoint. -/
private theorem inner_map_left (I : V →ₗᵢ[ℝ] V) (hI : ∀ v, I (I v) = -v) (v w : V) :
    ⟪I v, w⟫_ℝ = -⟪v, I w⟫_ℝ := by
  have h := I.inner_map_map v (I w)
  rw [hI w, inner_neg_right] at h
  linarith [h]

variable (e) in
/-- The projections onto the span of `e` of the vectors `I eⱼ`. -/
private def projectedImages (I : V →ₗᵢ[ℝ] V)
    [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection] :
    ι → V :=
  fun j => (Submodule.span ℝ (Set.range e)).starProjection (I (e j))

variable [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection]

private theorem projectedImages_mem (I : V →ₗᵢ[ℝ] V) (j : ι) :
    projectedImages e I j ∈ Submodule.span ℝ (Set.range e) :=
  Submodule.starProjection_apply_mem _ _

private theorem norm_projectedImages_le (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V) (j : ι) :
    ‖projectedImages e I j‖ ≤ 1 :=
  (Submodule.norm_starProjection_apply_le _ _).trans (by rw [I.norm_map, he.1 j])

omit [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection] in
/-- Parseval's identity in the orthonormal family `e`, for vectors of its span. -/
private theorem inner_eq_sum [Fintype ι] (he : Orthonormal ℝ e) {x y : V}
    (hx : x ∈ Submodule.span ℝ (Set.range e)) (hy : y ∈ Submodule.span ℝ (Set.range e)) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ := by
  set W := Submodule.span ℝ (Set.range e)
  have he_mem : ∀ i, e i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let b : OrthonormalBasis ι ℝ W := OrthonormalBasis.mk
    (v := fun i => (⟨e i, he_mem i⟩ : W))
    ⟨fun i => by simpa using he.1 i, fun i j hij => by simpa using he.2 hij⟩ (by
      rintro ⟨x, hx⟩ -
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx)
  have hb : ∀ i, (b i : V) = e i := fun i =>
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk _ _) i)
  have := b.sum_inner_mul_inner ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Submodule.coe_inner, hb] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by rw [real_inner_comm x]

/-- `A Aᵀ` is the Gram matrix of the projected vectors `projectedImages e I`. -/
private theorem mul_transpose_self [Fintype ι] (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ) * (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ)ᵀ =
      gram ℝ (projectedImages e I) := by
  have hproj : ∀ i j, ⟪e i, I (e j)⟫_ℝ = ⟪e i, projectedImages e I j⟫_ℝ := by
    intro i j
    have h0 := Submodule.starProjection_inner_eq_zero (K := Submodule.span ℝ (Set.range e))
      (I (e j)) (e i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_sub_left] at h0
    rw [real_inner_comm (I (e j)) (e i), real_inner_comm (projectedImages e I j) (e i)]
    exact sub_eq_zero.mp h0
  ext j k
  rw [Matrix.mul_apply, gram_apply,
    inner_eq_sum he (projectedImages_mem I j) (projectedImages_mem I k)]
  refine sum_congr rfl fun i _ => ?_
  simp only [transpose_apply, of_apply, ← hproj, real_inner_comm (e i)]

/-- `1 - G` is positive semidefinite, for the Gram matrix `G` of the projected vectors. -/
private theorem one_sub_gram_posSemidef [Finite ι] [DecidableEq ι] (he : Orthonormal ℝ e)
    (I : V →ₗᵢ[ℝ] V) : ((1 : Matrix ι ι ℝ) - gram ℝ (projectedImages e I)).PosSemidef := by
  have := Fintype.ofFinite ι
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_one.sub (posSemidef_gram ℝ _).isHermitian
  · intro x
    set W := Submodule.span ℝ (Set.range e)
    set y : V := ∑ i, x i • I (e i)
    have hsum : ∑ i, x i • projectedImages e I i = W.starProjection y := by
      simp only [y, projectedImages, map_sum, map_smul]
      rfl
    have hG : star x ⬝ᵥ (gram ℝ (projectedImages e I) *ᵥ x) = ‖W.starProjection y‖ ^ 2 := by
      rw [star_dotProduct_gram_mulVec, ← hsum, real_inner_self_eq_norm_sq]
    have h1 : star x ⬝ᵥ x = ‖y‖ ^ 2 := by
      have h2 : star x ⬝ᵥ (gram ℝ (fun j => I (e j)) *ᵥ x) = ‖y‖ ^ 2 := by
        rw [star_dotProduct_gram_mulVec]
        exact real_inner_self_eq_norm_sq _
      have hg : gram ℝ (fun j => I (e j)) = 1 :=
        gram_eq_one_iff_orthonormal.mpr (he.comp_linearIsometry I)
      rwa [hg, one_mulVec] at h2
    rw [sub_mulVec, one_mulVec, dotProduct_sub, h1, hG]
    have : ‖W.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le W y) 2
    linarith

omit [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection] in
/-- The eigenvalues of a matrix `G` with `0 ≤ G ≤ 1` are at most `1`. -/
private theorem eigenvalues_le_one [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef)
    (h1G : ((1 : Matrix ι ι ℝ) - G).PosSemidef) (i : ι) :
    hG.isHermitian.eigenvalues i ≤ 1 := by
  set hGherm := hG.isHermitian
  set v : ι → ℝ := ⇑(hGherm.eigenvectorBasis i)
  have hev : G *ᵥ v = hGherm.eigenvalues i • v := hGherm.mulVec_eigenvectorBasis i
  have hpsd : 0 ≤ star v ⬝ᵥ ((1 - G) *ᵥ v) := h1G.dotProduct_mulVec_nonneg v
  have hdot1 : star v ⬝ᵥ v = 1 := by
    have h1 : ⟪hGherm.eigenvectorBasis i, hGherm.eigenvectorBasis i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hGherm.eigenvectorBasis.orthonormal.1 i]
      norm_num
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rwa [dotProduct_comm] at h1
  rw [sub_mulVec, one_mulVec, hev, dotProduct_sub, dotProduct_smul, hdot1, smul_eq_mul,
    mul_one] at hpsd
  linarith [hpsd]

omit [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection] in
/-- `det G = ∏ eigenvalues`, for a real symmetric matrix `G`. -/
private theorem det_eq_prod [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.IsHermitian) :
    G.det = ∏ i, hG.eigenvalues i := by
  rw [hG.det_eq_prod_eigenvalues]
  simp

omit [(Submodule.span ℝ (Set.range e)).HasOrthogonalProjection] in
/-- For a real skew matrix `A` with `A * A = -1`, `det A = 1`: the hermitian matrix `i A` squares
to `1`, so its eigenvalues are `±1`, and they sum to `tr (i A) = 0`. -/
private theorem det_eq_one_of_mul_self_eq_neg_one [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hskew : Aᵀ = -A)
    (hAA : A * A = -1) : A.det = 1 := by
  have hAskew : ∀ i j, A j i = -A i j := fun i j => by
    simpa using congrFun (congrFun hskew i) j
  set H : Matrix ι ι ℂ := Complex.I • A.map Complex.ofRealHom
  have hHentry : ∀ i j, H i j = Complex.I * (A i j : ℂ) := fun i j => rfl
  have hHherm : H.IsHermitian := by
    ext i j
    rw [conjTranspose_apply, hHentry, hHentry, hAskew i j, Complex.ofReal_neg, star_mul,
      star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hHsq : H * H = 1 := by
    ext i j
    have h := congrFun (congrFun hAA i) j
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    simp only [hHentry]
    calc ∑ k, Complex.I * (A i k : ℂ) * (Complex.I * (A k j : ℂ))
        = -((∑ k, A i k * A k j : ℝ) : ℂ) := by
          push_cast
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun k _ => ?_
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = (1 : Matrix ι ι ℂ) i j := by
          rw [h]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [one_apply_ne hij]
  -- The eigenvalues of `H` are `±1`.
  have heig_pm : ∀ i, hHherm.eigenvalues i = 1 ∨ hHherm.eigenvalues i = -1 := by
    intro i
    set v : ι → ℂ := ⇑(hHherm.eigenvectorBasis i)
    have hv0 : v ≠ 0 := by
      intro hzero
      have hb0 : hHherm.eigenvectorBasis i = 0 :=
        WithLp.ofLp_injective (p := 2) (by simpa [v] using hzero)
      have hnorm := hHherm.eigenvectorBasis.orthonormal.1 i
      rw [hb0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv0 (funext hc)
    have hev : H *ᵥ v = (hHherm.eigenvalues i : ℂ) • v := by
      have := hHherm.mulVec_eigenvectorBasis i
      rwa [RCLike.real_smul_eq_coe_smul (K := ℂ)] at this
    have hsqv : H *ᵥ (H *ᵥ v) = v := by rw [mulVec_mulVec, hHsq, one_mulVec]
    rw [hev, mulVec_smul, hev, smul_smul] at hsqv
    have hcoord := congrFun hsqv k
    simp only [Pi.smul_apply, smul_eq_mul] at hcoord
    have hlsq : ((hHherm.eigenvalues i : ℂ)) * (hHherm.eigenvalues i : ℂ) = 1 :=
      mul_right_cancel₀ hk (by rw [one_mul]; exact hcoord)
    have hlsqR : hHherm.eigenvalues i ^ 2 = 1 := by exact_mod_cast (pow_two _).trans hlsq
    exact sq_eq_one_iff.mp hlsqR
  -- They sum to `tr H = 0`.
  have hsumR : ∑ i, hHherm.eigenvalues i = 0 := by
    have h1 := hHherm.trace_eq_sum_eigenvalues
    have h0 : H.trace = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [diag_apply, hHentry, show A i i = 0 by linarith [hAskew i i]]
      simp
    rw [h0] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, h1]
    rfl
  -- Hence there are as many eigenvalues `1` as `-1`.
  set P := univ.filter fun i => hHherm.eigenvalues i = 1
  set N := univ.filter fun i => ¬ hHherm.eigenvalues i = 1
  have hP : ∀ i ∈ P, hHherm.eigenvalues i = 1 := fun i hi => (mem_filter.mp hi).2
  have hN : ∀ i ∈ N, hHherm.eigenvalues i = -1 := fun i hi =>
    (heig_pm i).resolve_left (mem_filter.mp hi).2
  have hcardPN : P.card = N.card := by
    have h := hsumR
    rw [← sum_filter_add_sum_filter_not univ (fun i => hHherm.eigenvalues i = 1),
      sum_eq_card_nsmul hP, sum_eq_card_nsmul hN] at h
    simp only [nsmul_eq_mul, mul_one, mul_neg] at h
    exact_mod_cast (by linarith : (P.card : ℝ) = N.card)
  have hcard : Fintype.card ι = 2 * N.card := by
    rw [← card_univ, ← card_filter_add_card_filter_not (fun i => hHherm.eigenvalues i = 1)]
    change P.card + N.card = _
    omega
  have hprod : ∏ i, hHherm.eigenvalues i = (-1) ^ N.card := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => hHherm.eigenvalues i = 1),
      prod_eq_one hP, one_mul, prod_congr rfl hN, prod_const]
  -- Compare `det H = ∏ eigenvalues = (-1) ^ N` with `det H = i ^ card · det A`.
  have hdetH : H.det = (-1 : ℂ) ^ N.card * (A.det : ℂ) := by
    have hmap : (A.map Complex.ofRealHom).det = (A.det : ℂ) :=
      (Complex.ofRealHom.map_det A).symm
    rw [det_smul, hmap, hcard, pow_mul, Complex.I_sq]
  have hdetH2 : H.det = (-1 : ℂ) ^ N.card := by
    rw [hHherm.det_eq_prod_eigenvalues]
    have : ∏ i, ((hHherm.eigenvalues i : ℝ) : ℂ) = (((-1 : ℝ) ^ N.card : ℝ) : ℂ) := by
      rw [← hprod]
      push_cast
      rfl
    rw [show (∏ i, (RCLike.ofReal (hHherm.eigenvalues i) : ℂ)) =
      ∏ i, ((hHherm.eigenvalues i : ℝ) : ℂ) from rfl, this]
    push_cast
    rfl
  rw [hdetH2] at hdetH
  have hne : (-1 : ℂ) ^ N.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have : (A.det : ℂ) = 1 := (mul_left_cancel₀ hne (by rw [mul_one]; exact hdetH)).symm
  exact_mod_cast this

end WirtingerDeterminant

open WirtingerDeterminant

/-- **Wirtinger's inequality (determinant form), absolute value.** Let `I` be a linear isometry of
a real inner product space `V` and `e : ι → V` a finite orthonormal family. Then the matrix
`A = (⟪I eᵢ, eⱼ⟫)ᵢⱼ` satisfies `|det A| ≤ 1`.

Source: D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
Exercise 1.2.9 (in the squared form). -/
theorem Orthonormal.abs_det_inner_map_apply_le_one [Fintype ι] [DecidableEq ι]
    (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V) :
    |(Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det| ≤ 1 := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  set A : Matrix ι ι ℝ := Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ
  have hG := posSemidef_gram ℝ (projectedImages e I)
  have hdet_sq : A.det ^ 2 = (gram ℝ (projectedImages e I)).det := by
    rw [← mul_transpose_self he I, det_mul, det_transpose]
    ring
  have hdetG_le : (gram ℝ (projectedImages e I)).det ≤ 1 := by
    rw [det_eq_prod hG.isHermitian]
    exact prod_le_one₀ (fun i _ => hG.eigenvalues_nonneg i)
      (fun i _ => eigenvalues_le_one hG (one_sub_gram_posSemidef he I) i)
  exact (sq_le_one_iff_abs_le_one _).mp (hdet_sq ▸ hdetG_le)

/-- **Wirtinger's inequality (determinant form).** Let `I` be a linear isometry of a real inner
product space `V` and `e : ι → V` a finite orthonormal family. Then the matrix
`A = (⟪I eᵢ, eⱼ⟫)ᵢⱼ` has determinant at most `1`. When `I` is an orthogonal complex structure
(`I (I v) = -v`), `A` is the matrix of the fundamental form `ω (v, w) = ⟪I v, w⟫` on the span
`W` of `e`. If `dim W = 2 m` and `vol_W` is the volume form of `W` for the orientation given by
`e`, then `ωᵐ|_W = m! · Pf(A) · vol_W` and `Pf(A)² = det A`, so the bound is equivalent to
Wirtinger's inequality `|ωᵐ|_W| ≤ m! · vol_W`.

Source: D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
Exercise 1.2.9 (in the squared form). -/
theorem Orthonormal.det_inner_map_apply_le_one [Fintype ι] [DecidableEq ι]
    (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det ≤ 1 :=
  le_trans (le_abs_self _) (he.abs_det_inner_map_apply_le_one I)

/-- **The equality case of Wirtinger's inequality (determinant form).** Let `I` be an orthogonal
complex structure on a real inner product space `V` (a linear isometry with `I (I v) = -v`) and
`e : ι → V` a finite orthonormal family. Then the matrix `(⟪I eᵢ, eⱼ⟫)ᵢⱼ` has determinant `1` if
and only if `I` maps every `eᵢ` into the span `W` of `e`, that is, `W` is a complex subspace
(`I W ⊆ W`; see `Orthonormal.det_inner_map_apply_eq_one_iff_map_le`).

Source: D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
Exercise 1.2.9 (in the squared form). -/
theorem Orthonormal.det_inner_map_apply_eq_one_iff [Fintype ι] [DecidableEq ι]
    (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V) (hI : ∀ v, I (I v) = -v) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det = 1 ↔
      ∀ i, I (e i) ∈ Submodule.span ℝ (Set.range e) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  set W := Submodule.span ℝ (Set.range e)
  set A : Matrix ι ι ℝ := Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ
  set u := projectedImages e I
  have hG := posSemidef_gram ℝ u
  have h1G := one_sub_gram_posSemidef he I
  set hGherm := hG.isHermitian
  have hdet_sq : A.det ^ 2 = (gram ℝ u).det := by
    rw [← mul_transpose_self he I, det_mul, det_transpose]
    ring
  constructor
  · intro hdet1
    have hdetG1 : (gram ℝ u).det = 1 := by rw [← hdet_sq, hdet1, one_pow]
    -- All eigenvalues of `G` are `1`.
    have heig1 : ∀ i, hGherm.eigenvalues i = 1 := by
      intro i
      by_contra hi
      have hlt : hGherm.eigenvalues i < 1 := lt_of_le_of_ne (eigenvalues_le_one hG h1G i) hi
      have hle2 : ∏ j, hGherm.eigenvalues j ≤ hGherm.eigenvalues i := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        exact mul_le_of_le_one_right (hG.eigenvalues_nonneg i)
          (prod_le_one₀ (fun j _ => hG.eigenvalues_nonneg j)
            (fun j _ => eigenvalues_le_one hG h1G j))
      rw [← det_eq_prod hGherm, hdetG1] at hle2
      linarith
    -- Hence `∑ ‖uⱼ‖² = tr G = card ι`, and since `‖uⱼ‖ ≤ 1`, every `‖uⱼ‖ = 1`.
    have hsum_eq : ∑ j, ‖u j‖ ^ 2 = Fintype.card ι := by
      have htr := hGherm.trace_eq_sum_eigenvalues
      simp only [heig1, RCLike.ofReal_real_eq_id, id, sum_const, card_univ, nsmul_eq_mul,
        mul_one] at htr
      rw [← htr]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_apply, gram_apply, real_inner_self_eq_norm_sq]
    have hsum1 : ∀ j, ‖u j‖ ^ 2 = 1 := by
      have hterm_nn : ∀ j ∈ univ, 0 ≤ 1 - ‖u j‖ ^ 2 := fun j _ => by
        nlinarith [norm_projectedImages_le he I j, norm_nonneg (u j)]
      have hsum0 : ∑ j, (1 - ‖u j‖ ^ 2) = 0 := by
        rw [sum_sub_distrib, hsum_eq, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_self]
      intro j
      linarith [(sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 j (mem_univ j)]
    -- So `I eⱼ` equals its projection onto `W`.
    intro j
    have horth : ⟪I (e j) - u j, u j⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (I (e j)) (u j) (projectedImages_mem I j)
    have hpyth : ‖I (e j)‖ ^ 2 = ‖u j‖ ^ 2 + ‖I (e j) - u j‖ ^ 2 := by
      conv_lhs => rw [show I (e j) = u j + (I (e j) - u j) by abel]
      rw [norm_add_sq_real, real_inner_comm, horth]
      ring
    have hres : ‖I (e j) - u j‖ ^ 2 = 0 := by
      have h1 : ‖I (e j)‖ = 1 := by rw [I.norm_map, he.1 j]
      nlinarith [hpyth, hsum1 j]
    have hIu : I (e j) = u j :=
      sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hres))
    rw [hIu]
    exact projectedImages_mem I j
  · intro hpres
    have hG1 : gram ℝ u = 1 := by
      have hu : u = fun j => I (e j) := funext fun j =>
        Submodule.starProjection_mem_subspace_eq_self ⟨I (e j), hpres j⟩
      rw [hu]
      exact gram_eq_one_iff_orthonormal.mpr (he.comp_linearIsometry I)
    have hskew : Aᵀ = -A := by
      ext i j
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      simp only [A, of_apply]
      rw [inner_map_left I hI, real_inner_comm]
    have hAA : A * A = -1 := by
      have h1 : A * Aᵀ = 1 := by rw [mul_transpose_self he I, hG1]
      rw [hskew, mul_neg, neg_eq_iff_eq_neg] at h1
      exact h1
    exact det_eq_one_of_mul_self_eq_neg_one hskew hAA

/-- **The equality case of Wirtinger's inequality (determinant form), subspace version.** Let `I`
be an orthogonal complex structure on a real inner product space `V` (a linear isometry with
`I (I v) = -v`) and `e : ι → V` a finite orthonormal family. Then the determinant of
`(⟪I eᵢ, eⱼ⟫)ᵢⱼ` is `1` if and only if `I` maps the span of `e` into itself.

Source: D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005),
Exercise 1.2.9 (in the squared form). -/
theorem Orthonormal.det_inner_map_apply_eq_one_iff_map_le [Fintype ι] [DecidableEq ι]
    (he : Orthonormal ℝ e) (I : V →ₗᵢ[ℝ] V)
    (hI : ∀ v, I (I v) = -v) :
    (Matrix.of fun i j => ⟪I (e i), e j⟫_ℝ).det = 1 ↔
      (Submodule.span ℝ (Set.range e)).map I.toLinearMap ≤ Submodule.span ℝ (Set.range e) := by
  rw [he.det_inner_map_apply_eq_one_iff I hI, Submodule.map_le_iff_le_comap, Submodule.span_le]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact h i
  · intro h i
    exact h ⟨i, rfl⟩
