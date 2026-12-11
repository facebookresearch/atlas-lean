/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Sylvester and Lyapunov matrix equations

Let `B` and `C` be real square matrices of the same size whose complexifications have no common
eigenvalue. Then `B X = X C` forces `X = 0` (Sylvester's theorem), so the Sylvester equation
`B X - X C = D` has a solution for every `D`, all four matrices being of that size. Taking `B = Mᵀ`
and `C = -M`: if no two complex eigenvalues of `M` add up to `0`, the Lyapunov equation
`Mᵀ P + P M = D` has a symmetric solution `P` for every symmetric `D`. No stability of `M` is
assumed, so `P` need not be definite; but when `Mᵀ P + P M = 1` and `M` has an eigenvalue with
positive real part, the quadratic form `v ↦ vᵀ P v` takes a positive value.

## Main results

* `Matrix.aeval_mul_eq_mul_aeval`: if `B X = X C`, then `p(B) X = X p(C)` for every polynomial `p`.
* `Matrix.eq_zero_of_mul_eq_mul_of_disjoint`: Sylvester's theorem, for real matrices whose
  complexifications have disjoint spectra.
* `Matrix.exists_mul_sub_mul_eq_of_disjoint`: if the complexifications of `B` and `C` have disjoint
  spectra, the Sylvester equation `B X - X C = D` is solvable for every `D`.
* `Matrix.exists_transpose_mul_add_mul_eq`: the Lyapunov equation `Mᵀ P + P M = D` has a symmetric
  solution when no two complex eigenvalues of `M` add up to `0` and `D` is symmetric.
* `Matrix.exists_dotProduct_mulVec_pos`: if `P` is symmetric, `Mᵀ P + P M = 1` and `M` has a
  complex eigenvalue with positive real part, then `vᵀ P v > 0` for some real vector `v`.
* `Matrix.dotProduct_transpose_mul_add_mul_mulVec`: for symmetric `P`,
  `xᵀ (Mᵀ P + P M) x = 2 (P x)ᵀ (M x)`.

## Implementation notes

For Sylvester's theorem, `p(B) X = X p(C)` with `p` the characteristic polynomial of `C`, so
`p(B) X = 0` by the Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`). Over `ℂ`, the spectral
mapping theorem (`spectrum.map_polynomial_aeval_of_nonempty`) shows that `0` is an eigenvalue of
`p(B)` only if `p` vanishes at an eigenvalue of `B`, that is, only if `B` and `C` share an
eigenvalue; so `p(B)` is invertible and `X = 0`. Solvability follows because an injective linear
endomorphism of a finite-dimensional space is surjective, and averaging a solution of the Lyapunov
equation with its transpose gives a symmetric one. For the positivity, if `w = u + i v` is a complex
eigenvector of `M` for an eigenvalue `a + i b`, then `uᵀ u + vᵀ v = 2 a (uᵀ P u + vᵀ P v)`.

Sylvester stated that `p x = x q` has a nonzero solution exactly when the matrices `p` and `q`
share a latent root; the proofs in this file are derived here.

## References

* J. J. Sylvester, "Sur l'équation en matrices px = xq", C. R. Acad. Sci. Paris 99 (1884), 67–71
  and 115–116; numbering of *The Collected Mathematical Papers of James Joseph Sylvester*, vol. IV,
  Cambridge University Press (1912), paper 25, pp. 176–180 (the version read).
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Polynomials preserve intertwining.** If `B X = X C` for square matrices over a commutative
ring, then `p(B) X = X p(C)` for every polynomial `p`.

Source: derived here, by induction on the polynomial. -/
theorem aeval_mul_eq_mul_aeval {R : Type*} [CommRing R] {B C X : Matrix ι ι R}
    (h : B * X = X * C) (p : R[X]) : aeval B p * X = X * aeval C p := by
  have hpow (n : ℕ) : B ^ n * X = X * C ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, mul_assoc, hpow, ← mul_assoc, Algebra.commutes,
      mul_assoc]

/-- **Sylvester's theorem.** Let `B` and `C` be real square matrices of the same size whose
complexifications have no common eigenvalue. If `B X = X C` for a square matrix `X` of that size,
then `X = 0`.

Source: J. J. Sylvester, "Sur l'équation en matrices px = xq", C. R. Acad. Sci. Paris 99 (1884),
67–71 and 115–116; numbering of *The Collected Mathematical Papers of James Joseph Sylvester*,
vol. IV, Cambridge University Press (1912), paper 25 (the version read), p. 177: `p x = x q` has a
nonzero solution exactly when `p` and `q` share a latent root. The proof here is derived from the
Cayley–Hamilton theorem and the spectral mapping theorem over the complex numbers. -/
theorem eq_zero_of_mul_eq_mul_of_disjoint {B C X : Matrix ι ι ℝ}
    (hBC : Disjoint (spectrum ℂ (B.map (algebraMap ℝ ℂ))) (spectrum ℂ (C.map (algebraMap ℝ ℂ))))
    (h : B * X = X * C) : X = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  have h0 : aeval B C.charpoly * X = 0 := by
    rw [aeval_mul_eq_mul_aeval h, aeval_self_charpoly, mul_zero]
  suffices hu : IsUnit (aeval B C.charpoly) from hu.mul_right_eq_zero.1 h0
  -- the complexification of `p(B)` is `p(B)` for the complexified matrices
  have hmap : (aeval B C.charpoly).map (algebraMap ℝ ℂ) =
      aeval (B.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)).charpoly := by
    have h1 := aeval_algHom_apply ((Algebra.ofId ℝ ℂ).mapMatrix (m := ι)) B C.charpoly
    rw [charpoly_map, aeval_map_algebraMap]
    exact h1.symm
  -- over `ℂ`, `p(B)` is invertible by the spectral mapping theorem
  have huC : IsUnit (aeval (B.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)).charpoly) := by
    by_contra hnu
    have h0mem : (0 : ℂ) ∈ spectrum ℂ
        (aeval (B.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)).charpoly) :=
      spectrum.zero_mem_iff ℂ |>.2 hnu
    rw [spectrum.map_polynomial_aeval_of_nonempty _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at h0mem
    obtain ⟨μ, hμB, hμ⟩ := h0mem
    have hμC : μ ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)) :=
      mem_spectrum_iff_isRoot_charpoly.2 hμ
    exact Set.disjoint_left.1 hBC hμB hμC
  rw [isUnit_iff_isUnit_det] at huC ⊢
  rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
    _root_.map_ne_zero] at huC
  exact isUnit_iff_ne_zero.2 huC

/-- **The Sylvester equation.** Let `B` and `C` be real square matrices of the same size whose
complexifications have no common eigenvalue. Then for every square matrix `D` of that size there is
a square matrix `X` of that size with `B X - X C = D`.

Source: derived here from Sylvester's theorem (`eq_zero_of_mul_eq_mul_of_disjoint`): the linear
map `X ↦ B X - X C` is injective, hence surjective. -/
theorem exists_mul_sub_mul_eq_of_disjoint {B C : Matrix ι ι ℝ}
    (hBC : Disjoint (spectrum ℂ (B.map (algebraMap ℝ ℂ))) (spectrum ℂ (C.map (algebraMap ℝ ℂ))))
    (D : Matrix ι ι ℝ) : ∃ X : Matrix ι ι ℝ, B * X - X * C = D := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := LinearMap.mulLeft ℝ B - LinearMap.mulRight ℝ C
  have hL (X : Matrix ι ι ℝ) : L X = B * X - X * C := rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    rw [hL, sub_eq_zero] at hX
    exact eq_zero_of_mul_eq_mul_of_disjoint hBC hX
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.1 hinj D
  exact ⟨X, hX⟩

/-- **The Lyapunov equation without stability.** Let `M` be a real square matrix such that no two
complex eigenvalues of `M` (equal or not) add up to `0`. Then for every symmetric `D` there is a
symmetric `P` with `Mᵀ P + P M = D`.

Source: derived here from Sylvester's theorem, through the Sylvester equation
(`exists_mul_sub_mul_eq_of_disjoint`) with `B = Mᵀ` and `C = -M`, averaging the solution with its
transpose. -/
theorem exists_transpose_mul_add_mul_eq {M : Matrix ι ι ℝ}
    (hM : ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ∀ ν ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)),
      μ + ν ≠ 0)
    {D : Matrix ι ι ℝ} (hD : Dᵀ = D) : ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ Mᵀ * P + P * M = D := by
  have hneg : (-M).map (algebraMap ℝ ℂ) = -M.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have hdisj : Disjoint (spectrum ℂ (Mᵀ.map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((-M).map (algebraMap ℝ ℂ))) := by
    rw [Set.disjoint_left]
    intro μ hμ hμ'
    rw [transpose_map, spectrum_transpose] at hμ
    rw [hneg, ← spectrum.neg_eq, Set.mem_neg] at hμ'
    exact hM μ hμ (-μ) hμ' (add_neg_cancel μ)
  obtain ⟨X, hX⟩ := exists_mul_sub_mul_eq_of_disjoint hdisj D
  have hX' : Mᵀ * X + X * M = D := by
    rw [mul_neg, sub_neg_eq_add] at hX
    exact hX
  have hXt : Mᵀ * Xᵀ + Xᵀ * M = D := by
    have h1 := congrArg transpose hX'
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hD] at h1
    rw [add_comm]
    exact h1
  refine ⟨(1 / 2 : ℝ) • (X + Xᵀ), ?_, ?_⟩
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul,
      show Mᵀ * X + Mᵀ * Xᵀ + (X * M + Xᵀ * M) = (Mᵀ * X + X * M) + (Mᵀ * Xᵀ + Xᵀ * M) by abel,
      hX', hXt, ← two_smul ℝ D, smul_smul]
    norm_num

omit [DecidableEq ι] in
/-- **The quadratic form of `Mᵀ P + P M`.** If `P` is a symmetric square matrix over a commutative
ring, then `xᵀ (Mᵀ P + P M) x = 2 (P x)ᵀ (M x)` for every vector `x`.

Source: derived here. -/
theorem dotProduct_transpose_mul_add_mul_mulVec {R : Type*} [CommRing R] {M P : Matrix ι ι R}
    (hP : Pᵀ = P) (x : ι → R) :
    x ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ x) = 2 * ((P *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, dotProduct_mulVec x P, ← mulVec_transpose, hP, dotProduct_comm (M *ᵥ x)]
  ring

/-- **A solution of the Lyapunov equation is positive somewhere.** Let `M` and `P` be real square
matrices with `P` symmetric and `Mᵀ P + P M = 1`. If `M` has a complex eigenvalue with positive
real part, then `vᵀ P v > 0` for some real vector `v`; in particular `P` is not negative
semidefinite.

Source: derived here. The proof uses the identity `uᵀ u + vᵀ v = 2 a (uᵀ P u + vᵀ P v)`, for a
complex eigenvector `w = u + i v` of `M` with eigenvalue `a + i b`. -/
theorem exists_dotProduct_mulVec_pos {M P : Matrix ι ι ℝ} (hP : Pᵀ = P)
    (hMP : Mᵀ * P + P * M = 1) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)))
    (hre : 0 < μ.re) : ∃ v : ι → ℝ, 0 < v ⬝ᵥ (P *ᵥ v) := by
  -- a complex eigenvector
  obtain ⟨w, hw0, hw⟩ : ∃ w : ι → ℂ, w ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ w = μ • w := by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← exists_mulVec_eq_zero_iff] at hμ
    obtain ⟨w, hw0, hw⟩ := hμ
    refine ⟨w, hw0, ?_⟩
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
      sub_eq_zero] at hw
    exact hw.symm
  -- its real and imaginary parts
  set u : ι → ℝ := fun i => (w i).re with hu_def
  set v : ι → ℝ := fun i => (w i).im with hv_def
  have hMu : M *ᵥ u = μ.re • u - μ.im • v := by
    ext i
    have h1 := congrArg (fun z : ι → ℂ => (z i).re) hw
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at h1
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu_def, hv_def]
    exact h1
  have hMv : M *ᵥ v = μ.im • u + μ.re • v := by
    ext i
    have h1 := congrArg (fun z : ι → ℂ => (z i).im) hw
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero] at h1
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_def, hv_def]
    rw [h1]
    ring
  -- `xᵀ x = 2 (P x)ᵀ (M x)` for every real vector `x`
  have hsymm (x y : ι → ℝ) : (P *ᵥ x) ⬝ᵥ y = (P *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hP]
  have key (x : ι → ℝ) : x ⬝ᵥ x = 2 * ((P *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
    rw [← dotProduct_transpose_mul_add_mul_mulVec hP, hMP, one_mulVec]
  have hsum : u ⬝ᵥ u + v ⬝ᵥ v = 2 * μ.re * ((P *ᵥ u) ⬝ᵥ u + (P *ᵥ v) ⬝ᵥ v) := by
    rw [key u, key v, hMu, hMv, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hsymm u v]
    simp only [smul_eq_mul]
    ring
  -- `uᵀ u + vᵀ v > 0` since `w ≠ 0`
  have hpos : 0 < u ⬝ᵥ u + v ⬝ᵥ v := by
    have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hv0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    refine lt_of_le_of_ne (add_nonneg hu0 hv0) fun h => hw0 ?_
    have hu : u = 0 := dotProduct_self_eq_zero.1 (by linarith)
    have hv : v = 0 := dotProduct_self_eq_zero.1 (by linarith)
    funext i
    apply Complex.ext
    · simpa [hu_def] using congrFun hu i
    · simpa [hv_def] using congrFun hv i
  have hpos' : 0 < (P *ᵥ u) ⬝ᵥ u + (P *ᵥ v) ⬝ᵥ v := by
    rw [hsum] at hpos
    exact pos_of_mul_pos_right hpos (by linarith)
  by_cases hu : 0 < (P *ᵥ u) ⬝ᵥ u
  · exact ⟨u, by rwa [dotProduct_comm]⟩
  · exact ⟨v, by rw [dotProduct_comm]; linarith⟩

end Matrix
