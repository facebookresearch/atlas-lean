/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Real and complex diagonalization

When the eigenvalues are real, both parts of each complex eigenvector are real eigenvectors
if nonzero. Multilinearity of the determinant selects one part per column without losing
linear independence.

## Main results

- `Matrix.real_diagonalization_iff_complex`: characterize real diagonalizability by complex
  diagonalizability and reality of the complex spectrum.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_conjugate_diagonal {K : Type*} [Field K] {P : Matrix n n K}
    (h : IsUnit P) (d : n → K) : spectrum K (P * diagonal d * P⁻¹) = Set.range d := by
  obtain ⟨u, rfl⟩ := h
  rw [← coe_units_inv, spectrum.units_conjugate, spectrum_diagonal]

private lemma conjugate_of_intertwine {K : Type*} [Field K] {A P D : Matrix n n K}
    (h : IsUnit P) (e : A * P = P * D) : A = P * D * P⁻¹ := by
  rw [← e, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), Matrix.mul_one]

-- Given independent complex rows, select their real or imaginary parts row by row.
private lemma exists_real_or_imag_rows {M : Matrix n n ℂ} (hM : M.det ≠ 0) :
    ∃ s : Finset n, det (s.piecewise (M.map Complex.re) (M.map Complex.im)) ≠ 0 := by
  classical
  let U := M.map Complex.re
  let V := M.map Complex.im
  let D := (detRowAlternating : (n → ℂ) [⋀^n]→ₗ[ℂ] ℂ).toMultilinearMap
  let u := U.map Complex.ofReal
  let v := V.map Complex.ofReal
  have h : M = u + Complex.I • v := by
    ext i j
    simpa [u, v, U, V, mul_comm] using (Complex.re_add_im (M i j)).symm
  by_contra! hz
  apply hM
  change D M = 0
  rw [h]
  calc
    D (u + Complex.I • v) = ∑ s : Finset n, D (s.piecewise u (Complex.I • v)) :=
      D.map_add_univ u (Complex.I • v)
    _ = 0 := ?_
  apply Finset.sum_eq_zero
  intro s _
  let W : Matrix n n ℝ := s.piecewise U V
  have hs : s.piecewise u (Complex.I • v) =
      fun i ↦ (if i ∈ s then (1 : ℂ) else Complex.I) • W.map Complex.ofReal i := by
    funext i j
    change (if i ∈ s then u i else (Complex.I • v) i) j =
      (if i ∈ s then (1 : ℂ) else Complex.I) * ((if i ∈ s then U i else V i) j : ℝ)
    by_cases hi : i ∈ s <;> simp [u, v, hi]
  rw [hs, D.map_smul_univ (fun i ↦ if i ∈ s then 1 else Complex.I) (W.map Complex.ofReal)]
  have hW : D (W.map Complex.ofReal) = 0 := by
    change (Complex.ofRealHom.mapMatrix W).det = 0
    rw [← Complex.ofRealHom.map_det W, show W.det = 0 from hz s, map_zero]
  rw [hW, smul_zero]

/-- **Real diagonalization from complex eigenvalues.** A real square matrix $A$ has a real
factorization $A=PDP^{-1}$ with $D$ diagonal and $P$ invertible if and only if its complexification
has such a factorization over $\mathbb C$ and every eigenvalue of the complexification is real.

Source: S. Treil, *Linear Algebra Done Wrong* (2017), Ch. 4, §2.6, Theorem 2.9, p. 112
(https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf), for real square matrices.
The formulation with arbitrary finite indices, including the empty index set, is derived here. -/
theorem real_diagonalization_iff_complex (A : Matrix n n ℝ) :
    (∃ (P : Matrix n n ℝ) (d : n → ℝ), IsUnit P ∧ A = P * diagonal d * P⁻¹) ↔
    (∃ (P : Matrix n n ℂ) (d : n → ℂ), IsUnit P ∧ A.map Complex.ofReal = P * diagonal d * P⁻¹) ∧
      ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), z.im = 0 := by
  constructor
  · rintro ⟨P, d, hP, h⟩
    let g : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
    have he : A * P = P * diagonal d := by
      rw [h, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP), Matrix.mul_one]
    have hc : A.map Complex.ofReal = g P * diagonal (Complex.ofReal ∘ d) * (g P)⁻¹ := by
      apply conjugate_of_intertwine (hP.map g)
      have hdiag : g (diagonal d) = diagonal (Complex.ofReal ∘ d) :=
        diagonal_map Complex.ofReal_zero
      change g A * g P = _
      simpa only [map_mul, hdiag] using congrArg g he
    refine ⟨⟨_, _, hP.map g, hc⟩, ?_⟩
    rw [hc, spectrum_conjugate_diagonal (hP.map g)]
    rintro _ ⟨j, rfl⟩
    rfl
  · rintro ⟨⟨P, d, hP, h⟩, hreal⟩
    have him (j : n) : (d j).im = 0 := hreal _ (by
      rw [h, spectrum_conjugate_diagonal hP]
      exact Set.mem_range_self j)
    have he : A.map Complex.ofReal * P = P * diagonal d := by
      rw [h, Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hP), Matrix.mul_one]
    obtain ⟨s, hs⟩ := exists_real_or_imag_rows (M := Pᵀ) (by
      rw [det_transpose]; exact ((isUnit_iff_isUnit_det _).mp hP).ne_zero)
    let Q : Matrix n n ℝ := (s.piecewise (Pᵀ.map Complex.re) (Pᵀ.map Complex.im) : Matrix n n ℝ)ᵀ
    have hQ : IsUnit Q := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rwa [show Q.det = _ from det_transpose _]))
    refine ⟨Q, Complex.re ∘ d, hQ, conjugate_of_intertwine hQ ?_⟩
    ext i j
    have hij := congrFun (congrFun he i) j
    rw [mul_diagonal, Matrix.mul_apply] at hij
    rw [mul_diagonal, Matrix.mul_apply]
    have hQij (k l : n) : Q k l = if l ∈ s then (P k l).re else (P k l).im := by
      change (if l ∈ s then (Pᵀ.map Complex.re) l else (Pᵀ.map Complex.im) l) k = _
      split_ifs <;> rfl
    by_cases hj : j ∈ s
    · simpa [hQij, hj, Complex.re_sum, Complex.mul_re, him] using congrArg Complex.re hij
    · simpa [hQij, hj, Complex.im_sum, Complex.mul_im, him] using congrArg Complex.im hij

end Matrix
