/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sharp determinant comparison for a sum with imaginary coefficient

For positive semidefinite complex Hermitian matrices $B,C$, the determinant of $B+C$ lies
between $|\det(B+iC)|$ and $(\sqrt{2})^n |\det(B+iC)|$. To compare the two determinants,
first factor a positive definite $B$ as $P^*P$ and diagonalize the single normalized matrix
$(P^{-1})^*CP^{-1}$. A continuity argument then includes singular $B$.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Matrix

private lemma scalar_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖(1 : ℂ) + Complex.I * t‖ ≤ 1 + t ∧
      1 + t ≤ Real.sqrt 2 * ‖(1 : ℂ) + Complex.I * t‖ := by
  have hsq : ‖(1 : ℂ) + Complex.I * t‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, sq]
  constructor
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * t‖ := norm_add_le _ _
      _ = _ := by simp [Complex.norm_real, abs_of_nonneg ht]
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
    nlinarith [sq_nonneg (1 - t)]

section

variable {n : Type*} [Fintype n] [DecidableEq n] {B C : Matrix n n ℂ}

/- A single positive semidefinite matrix normalizes the determinant for every scalar. -/
private theorem normalize_det_family (hB : B.PosDef) (hC : C.PosSemidef) :
    ∃ H : Matrix n n ℂ, H.PosSemidef ∧
      ∀ z : ℂ, (B + z • C).det = B.det * (1 + z • H).det := by
  obtain ⟨P, hP, hB_eq⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hB.isStrictlyPositive
  change B = Pᴴ * P at hB_eq
  let H := P⁻¹ᴴ * C * P⁻¹
  have hinv : P⁻¹ * P = 1 := P.nonsing_inv_mul (P.isUnit_iff_isUnit_det.mp hP)
  have hleft : Pᴴ * P⁻¹ᴴ = 1 := by simpa using congrArg Matrix.conjTranspose hinv
  have hC_eq : Pᴴ * H * P = C := by
    dsimp only [H]
    rw [← mul_assoc, ← mul_assoc, hleft, one_mul, mul_assoc, hinv, mul_one]
  refine ⟨H, hC.conjTranspose_mul_mul_same P⁻¹, fun z ↦ ?_⟩
  have hfactor : B + z • C = Pᴴ * (1 + z • H) * P := by
    rw [mul_add, mul_one, add_mul, mul_smul_comm, smul_mul_assoc, hC_eq, hB_eq]
  rw [hfactor, hB_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  ac_rfl

/- The norm at `I` and the real part at `1` have the same nonnegative scale factor. -/
private theorem normalize_det (hB : B.PosDef) (hC : C.PosSemidef) :
    ∃ (H : Matrix n n ℂ) (t : ℝ), H.PosSemidef ∧ 0 ≤ t ∧
      ‖(B + Complex.I • C).det‖ = t * ‖(1 + Complex.I • H).det‖ ∧
      (B + C).det.re = t * (1 + H).det.re := by
  obtain ⟨H, hH, hdet⟩ := normalize_det_family hB hC
  refine ⟨H, ‖B.det‖, hH, norm_nonneg _, ?_, ?_⟩
  · rw [hdet, norm_mul]
  · have h := hdet 1
    rw [Complex.eq_coe_norm_of_nonneg hB.det_pos.le] at h
    simpa [Complex.mul_re] using congrArg Complex.re h

end

variable {n : Type*} [Fintype n] [DecidableEq n]

/- The determinant of an affine function of a Hermitian matrix factors over its spectrum. -/
private theorem det_shift_hermitian_spectral (H : Matrix n n ℂ) (hH : H.IsHermitian) (z : ℂ) :
    (1 + z • H).det = ∏ j, (1 + z * (hH.eigenvalues j : ℂ)) := by
  let U := hH.eigenvectorUnitary
  let D := Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ))
  let Q := Unitary.conjStarAlgAut ℂ _ U
  have hQD : Q D = H := hH.spectral_theorem.symm
  calc
    (1 + z • H).det = (Q (1 + z • D)).det := by rw [map_add, map_one, map_smul, hQD]
    _ = (1 + z • D).det := by
      change ((U : Matrix n n ℂ) * (1 + z • D) * (star U : Matrix n n ℂ)).det = _
      rw [Matrix.det_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    _ = _ := by
      dsimp only [D]
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
      rfl

/- Comparing the affine factors at each eigenvalue gives the two determinant bounds. -/
private theorem normalized_bounds (H : Matrix n n ℂ) (hH : H.PosSemidef) :
    ‖((1 : Matrix n n ℂ) + Complex.I • H).det‖ ≤ ((1 : Matrix n n ℂ) + H).det.re ∧
      ((1 : Matrix n n ℂ) + H).det.re ≤
        Real.sqrt 2 ^ Fintype.card n * ‖((1 : Matrix n n ℂ) + Complex.I • H).det‖ := by
  let e := hH.isHermitian.eigenvalues
  have hI : ‖(1 + Complex.I • H).det‖ = ∏ j, ‖1 + Complex.I * (e j : ℂ)‖ := by
    rw [det_shift_hermitian_spectral H hH.isHermitian, norm_prod]
  have hreal : (1 + H).det = ((∏ j, (1 + e j)) : ℝ) := by
    simpa [e, Complex.ofReal_prod] using det_shift_hermitian_spectral H hH.isHermitian 1
  rw [hI, hreal, Complex.ofReal_re]
  have he (j : n) : 0 ≤ e j := hH.eigenvalues_nonneg j
  constructor
  · exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => (scalar_bound _ (he j)).1)
  · calc
      ∏ j, (1 + e j) ≤ ∏ j, (Real.sqrt 2 * ‖1 + Complex.I * (e j : ℂ)‖) :=
        Finset.prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (he j))
          (fun j _ => (scalar_bound _ (he j)).2)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp

/- The two determinant bounds with real upper factor `k`. -/
private def both (B C : Matrix n n ℂ) (k : ℝ) : Prop :=
  ‖(B + Complex.I • C).det‖ ≤ (B + C).det.re ∧ (B + C).det.re ≤ k * ‖(B + Complex.I • C).det‖

/- For fixed semidefinite `C`, bounds valid for every positive definite `B` remain valid
for positive semidefinite `B`, by adding a positive multiple of the identity and taking a limit. -/
private theorem extend_bounds {B C : Matrix n n ℂ} {k : ℝ} (hB : B.PosSemidef)
    (hpos : ∀ B' : Matrix n n ℂ, B'.PosDef → both B' C k) : both B C k := by
  let A (t : ℝ) := B + t • (1 : Matrix n n ℂ)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hn : Continuous (fun t ↦ ‖(A t + Complex.I • C).det‖) :=
    (hA.add continuous_const).matrix_det.norm
  have hr : Continuous (fun t ↦ (A t + C).det.re) :=
    Complex.continuous_re.comp (hA.add continuous_const).matrix_det
  have hclosed : IsClosed {t : ℝ | both (A t) C k} :=
    (isClosed_le hn hr).inter (isClosed_le hr (continuous_const.mul hn))
  have hsub : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | both (A t) C k} := fun t ht ↦
    hpos (A t) (Matrix.PosDef.posSemidef_add hB (Matrix.PosDef.one.smul ht))
  have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  simpa [A] using (closure_minimal hsub hclosed hzero : both (A 0) C k)

/-- **Determinant comparison for two positive semidefinite Hermitian matrices.**

Let $B,C$ be complex Hermitian positive semidefinite matrices of order $n$. Then
$|\det(B+iC)|\le\det(B+C)\le 2^{n/2}|\det(B+iC)|$. The determinant in the middle is real and
nonnegative; the real part in the statement simply reads it as a real number. Neither matrix
needs to be invertible, and they need not commute.

Source: M. Lin, *Fischer type determinantal inequalities for accretive–dissipative matrices*,
Linear Algebra and its Applications 438 (2013), no. 6, 2808–2812
([DOI](https://doi.org/10.1016/j.laa.2012.11.016)), read in
[arXiv:1209.4949v2, Lemma 6, Eq. (2.2), pp. 2–3](https://arxiv.org/pdf/1209.4949v2#page=2).
Lin notes that the two inequalities follow respectively from [6, Theorem 2.2] and
[1, Theorem 1.1] and gives a direct proof there; neither earlier work was consulted. -/
public theorem det_add_I_smul_comparison {B C : Matrix n n ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) :
    ‖(B + Complex.I • C).det‖ ≤ (B + C).det.re ∧
      (B + C).det.re ≤ Real.sqrt 2 ^ Fintype.card n * ‖(B + Complex.I • C).det‖ := by
  apply extend_bounds hB
  intro P hP
  obtain ⟨H, t, hH, ht, hi, hr⟩ := normalize_det hP hC
  obtain ⟨h₁, h₂⟩ := normalized_bounds H hH
  unfold both
  rw [hi, hr]
  refine ⟨mul_le_mul_of_nonneg_left h₁ ht, ?_⟩
  calc
    _ ≤ t * ((Real.sqrt 2 ^ Fintype.card n) * ‖(1 + Complex.I • H).det‖) :=
      mul_le_mul_of_nonneg_left h₂ ht
    _ = _ := mul_left_comm ..

private lemma id_dets (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((1 : Matrix ι ι ℂ) + 1).det.re = (2 : ℝ) ^ Fintype.card ι ∧
      ‖((1 : Matrix ι ι ℂ) + Complex.I • (1 : Matrix ι ι ℂ)).det‖ =
        Real.sqrt 2 ^ Fintype.card ι := by
  have hdiag (c : ℂ) : (1 : Matrix ι ι ℂ) + c • 1 = (1 + c) • 1 := by
    rw [add_smul, one_smul]
  have hn : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  constructor
  · have he := hdiag 1
    rw [one_smul, show (1 : ℂ) + 1 = 2 by norm_num] at he
    rw [he, det_smul, det_one, mul_one]
    norm_cast
  · rw [hdiag, det_smul, det_one, mul_one, norm_pow, hn]

/-- **Optimal upper factor in the determinant comparison.**

If $k$ satisfies $\det(B+C)\le k|\det(B+iC)|$ for every pair of positive semidefinite complex
Hermitian matrices of order $n$, then $k\ge 2^{n/2}$. The pair $B=C=I$ attains equality:
$\det(2I)=2^n$ and $|\det((1+i)I)|=(\sqrt{2})^n$.

Source: M. Lin, *Fischer type determinantal inequalities for accretive–dissipative matrices*,
Linear Algebra and its Applications 438 (2013), no. 6, 2808–2812
([DOI](https://doi.org/10.1016/j.laa.2012.11.016)), read in
[arXiv:1209.4949v2, Lemma 6, Eq. (2.2), pp. 2–3](https://arxiv.org/pdf/1209.4949v2#page=2).
Its optimality is derived here by substituting identity matrices. -/
public theorem sqrt_two_pow_le_det_comparison_factor (n : Type*) [Fintype n] [DecidableEq n] (k : ℝ)
    (h : ∀ B C : Matrix n n ℂ, B.PosSemidef → C.PosSemidef →
      (B + C).det.re ≤ k * ‖(B + Complex.I • C).det‖) : Real.sqrt 2 ^ Fintype.card n ≤ k := by
  have h₁ := h 1 1 Matrix.PosSemidef.one Matrix.PosSemidef.one
  rw [(id_dets n).1, (id_dets n).2] at h₁
  have e : (2 : ℝ) ^ Fintype.card n =
      (Real.sqrt 2 ^ Fintype.card n) * (Real.sqrt 2 ^ Fintype.card n) := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [e] at h₁
  exact le_of_mul_le_mul_right h₁ (by positivity)

end Matrix
