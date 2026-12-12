/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import MathlibExt.Analysis.InnerProductSpace.FiniteFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-order critical points of the complex frame potential

View a family of unit vectors as the columns of a complex matrix. Compute the real differential
of the squared Frobenius norm of its Gram matrix, then restrict it to directions tangent to
the product of column spheres. First-order stationarity does not assert minimality.
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

namespace MathlibExt.Analysis.InnerProductSpace.FiniteFrame

variable {d n : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
private abbrev M (d n : ℕ) := Matrix (Fin d) (Fin n) ℂ
private abbrev cols (Z : M d n) (j : Fin n) : E d := WithLp.toLp 2 (Z.col j)

private lemma potential (Z : M d n) :
    ‖Zᴴ * Z‖ ^ 2 = ∑ i, ∑ j, ‖⟪cols Z i, cols Z j⟫_ℂ‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two]; congr 1; ext i; congr 1; ext j; rw [← inner_matrix_col_col]; rfl
  · positivity

private lemma real_scalar (a b : ℂ) : ⟪a, b⟫_ℝ = (conj a * b).re := by
  rw [real_inner_eq_re_inner ℂ]; change (b * conj a).re = _; rw [mul_comm]

private lemma line_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x w : X) :
    HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x

private lemma deriv_sum (z h : Fin n → E d) :
    HasDerivAt (fun t : ℝ ↦ ∑ i, ∑ j, ‖⟪z i + t • h i, z j + t • h j⟫_ℂ‖ ^ 2)
      (4 * ∑ j, (⟪frameOperator (𝕜 := ℂ) z (z j), h j⟫_ℂ).re) 0 := by
  have hd (i : Fin n) := line_deriv (z i) (h i)
  let g := fun i j ↦ (conj ⟪z i, z j⟫_ℂ * ⟪z i, h j⟫_ℂ).re
  have he (i j) : HasDerivAt (fun t : ℝ ↦ ‖⟪z i + t • h i, z j + t • h j⟫_ℂ‖ ^ 2)
      (2 * (g i j + g j i)) 0 := by
    have h0 := ((hd i).inner ℂ (hd j)).norm_sq
    have hs : (conj ⟪z i, z j⟫_ℂ * ⟪h i, z j⟫_ℂ).re = g j i := by
      dsimp only [g]; rw [inner_conj_symm (z i) (z j), ← inner_conj_symm (h i) (z j), ← map_mul]
      rfl
    simpa only [zero_smul, add_zero, real_scalar, mul_add, Complex.add_re, hs, g] using h0
  have hs := HasDerivAt.fun_sum (u := univ) fun i _ ↦
    HasDerivAt.fun_sum (u := univ) fun j _ ↦ he i j
  convert hs using 1
  simp only [inner_frameOperator_apply, Complex.re_sum]
  change 4 * (∑ j, ∑ i, g i j) = _
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm (f := fun i j ↦ 2 * g i j)]
  simp only [← Finset.mul_sum]; ring

private lemma col_diff (i : Fin n) : Differentiable ℝ (fun Z : M d n ↦ cols Z i) := by
  let L : M d n →ₗ[ℝ] E d :=
    { toFun := fun Z ↦ cols Z i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact L.toContinuousLinearMap.differentiable

private lemma derivative (Z H : M d n) :
    fderiv ℝ (fun X : M d n ↦ ‖Xᴴ * X‖ ^ 2) Z H =
      4 * ∑ j, (⟪frameOperator (𝕜 := ℂ) (cols Z) (cols Z j), cols H j⟫_ℂ).re := by
  let F := fun X : M d n ↦ ‖Xᴴ * X‖ ^ 2
  have hF : Differentiable ℝ F := by
    change Differentiable ℝ (fun X : M d n ↦ ‖Xᴴ * X‖ ^ 2)
    simp_rw [potential]
    apply Differentiable.fun_sum; intro i _; apply Differentiable.fun_sum; intro j _
    exact ((col_diff i).inner ℂ (col_diff j)).norm_sq ℂ
  have hh : HasDerivAt (fun t : ℝ ↦ F (Z + t • H)) (fderiv ℝ F Z H) 0 := by
    have hv : HasFDerivAt F (fderiv ℝ F Z) (Z + (0 : ℝ) • H) := by simpa using (hF Z).hasFDerivAt
    exact hv.comp_hasDerivAt 0 (line_deriv _ _)
  have he : (fun t : ℝ ↦ F (Z + t • H)) = fun t : ℝ ↦
      ∑ i, ∑ j, ‖⟪cols Z i + t • cols H i, cols Z j + t • cols H j⟫_ℂ‖ ^ 2 := by
    funext t; exact potential _
  rw [he] at hh; exact hh.unique (deriv_sum (cols Z) (cols H))

private lemma op_col (Z : M d n) (j : Fin n) : frameOperator (𝕜 := ℂ) (cols Z) (cols Z j) =
    toEuclideanLin (Z * Zᴴ) (cols Z j) := by
  rw [frameOperator_apply]; ext k
  change (∑ i, ⟪cols Z i, cols Z j⟫_ℂ • cols Z i).ofLp k = ((Z * Zᴴ) *ᵥ Z.col j) k
  rw [← mulVec_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ i, ⟪cols Z i, cols Z j⟫_ℂ * Z k i) = ∑ i, Z k i * (Zᴴ *ᵥ Z.col j) i
  apply sum_congr rfl; intro i _; rw [mul_comm]; congr 1; exact inner_matrix_col_col Z Z i j

/-- **Real differential of the complex frame potential.** On the ambient matrix space, the
real derivative of $Z\mapsto\|Z^*Z\|_F^2$ applied to $H$ is four times the sum of the real
inner products of the columns of $ZZ^*Z$ with the corresponding columns of $H$.

Source: D. G. Mixon, T. Needham, C. Shonkwiler and S. Villar, *Three proofs of the
Benedetto–Fickus theorem*, in *Sampling, Approximation, and Signal Analysis* (2023), 371–391,
[DOI](https://doi.org/10.1007/978-3-031-41130-4_14), read in
[arXiv:2112.02916v1, Lemma 1, pp. 5–6](https://arxiv.org/pdf/2112.02916v1#page=5).
The displayed gradient is paired here with a perturbation using the real inner product. -/
theorem framePotential_fderiv_apply (Z H : Matrix (Fin d) (Fin n) ℂ) :
    fderiv ℝ (fun X : Matrix (Fin d) (Fin n) ℂ ↦ ‖Xᴴ * X‖ ^ 2) Z H = 4 * ∑ j,
      (⟪toEuclideanLin (Z * Zᴴ) (WithLp.toLp 2 (Z.col j)), WithLp.toLp 2 (H.col j)⟫_ℂ).re := by
  simp only [derivative, op_col, cols]

private lemma tangent_iff (Z : M d n) (hu : ∀ j, ‖cols Z j‖ = 1) :
    (∀ H : M d n, (∀ j, (⟪cols Z j, cols H j⟫_ℂ).re = 0) →
      fderiv ℝ (fun X : M d n ↦ ‖Xᴴ * X‖ ^ 2) Z H = 0) ↔
    ∀ j, ∃ a : ℝ, frameOperator (𝕜 := ℂ) (cols Z) (cols Z j) = a • cols Z j := by
  let z := cols Z
  let S := frameOperator (𝕜 := ℂ) z
  constructor
  · intro hc j
    let a := (⟪z j, S (z j)⟫_ℂ).re
    let w := S (z j) - a • z j
    have ht : (⟪z j, w⟫_ℂ).re = 0 := by
      change (⟪z j, S (z j) - (a : ℂ) • z j⟫_ℂ).re = 0
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, show ‖z j‖ = 1 from hu j]
      simp [a]
    let H : M d n := Matrix.of fun i k ↦ if k = j then w i else 0
    have hcol (k : Fin n) : cols H k = if k = j then w else 0 := by
      split_ifs with h <;> ext i <;> simp [H, h, Matrix.col]
    have htH (k : Fin n) : (⟪cols Z k, cols H k⟫_ℂ).re = 0 := by
      rw [hcol]; split_ifs with h
      · subst k; exact ht
      · simp
    have hzero := hc H htH
    rw [derivative] at hzero
    simp only [hcol] at hzero
    have hh : (⟪S (z j), w⟫_ℂ).re = 0 := by
      simpa only [apply_ite, inner_zero_right, Complex.zero_re, sum_ite_eq', mem_univ, ite_true,
        mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hzero
    refine ⟨a, sub_eq_zero.mp ?_⟩
    have hww : (⟪w, w⟫_ℂ).re = 0 := by
      change (⟪S (z j) - (a : ℂ) • z j, w⟫_ℂ).re = 0
      simp only [inner_sub_left, Complex.sub_re, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul, hh, ht, mul_zero, sub_zero]
    change RCLike.re ⟪w, w⟫_ℂ = 0 at hww
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hww
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
  · intro hs H ht
    rw [derivative]; apply mul_eq_zero_of_right; apply sum_eq_zero; intro j _
    obtain ⟨a, ha⟩ := hs j
    rw [ha]; change (⟪(a : ℂ) • cols Z j, cols H j⟫_ℂ).re = 0
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ht, mul_zero]

/-- **First-order critical points of the complex frame potential.** On the product of complex
unit spheres, $Z$ is a first-order critical point of $\|Z^*Z\|_F^2$ exactly when each column
$z_j$ is an eigenvector of $ZZ^*$. Critical means the real Fréchet derivative of the ambient
potential vanishes on every tangent direction $H$, that is, every matrix satisfying
$\operatorname{Re}\langle z_j,h_j\rangle=0$ for each column. Spanning is not assumed.

Source: D. G. Mixon, T. Needham, C. Shonkwiler and S. Villar, *Three proofs of the
Benedetto–Fickus theorem*, in *Sampling, Approximation, and Signal Analysis* (2023), 371–391,
[DOI](https://doi.org/10.1007/978-3-031-41130-4_14), read in
[arXiv:2112.02916v1, Proposition 4, p. 6](https://arxiv.org/pdf/2112.02916v1#page=6).
Mixon et al. note on [p. 3](https://arxiv.org/pdf/2112.02916v1#page=3) that Benedetto and Fickus
[4] used Lagrange multipliers to characterize the critical points; [4] was not consulted here.
The source uses real Lagrange multipliers, with a separate clause for dependent constraint
gradients (p. 4). Here the constraint gradients are nonzero on disjoint columns, so the
multiplier condition is equivalent to vanishing on all real tangent directions.
The empty family is included vacuously. This is not the local-minimizer theorem. -/
theorem framePotential_critical_iff (Z : Matrix (Fin d) (Fin n) ℂ)
    (hu : ∀ j, ‖(WithLp.toLp 2 (Z.col j) : EuclideanSpace ℂ (Fin d))‖ = 1) :
    (∀ H : Matrix (Fin d) (Fin n) ℂ,
      (∀ j, (⟪WithLp.toLp 2 (Z.col j), WithLp.toLp 2 (H.col j)⟫_ℂ).re = 0) →
      fderiv ℝ (fun X : Matrix (Fin d) (Fin n) ℂ ↦ ‖Xᴴ * X‖ ^ 2) Z H = 0) ↔
    ∀ j, ∃ c : ℂ,
      Module.End.HasEigenvector (toEuclideanLin (Z * Zᴴ)) c (WithLp.toLp 2 (Z.col j)) := by
  rw [tangent_iff Z hu]; apply forall_congr'; intro j
  have hn : cols Z j ≠ 0 := by intro h; simpa [h] using hu j
  constructor
  · rintro ⟨a, ha⟩; refine ⟨(a : ℂ), ?_, hn⟩
    apply Module.End.mem_eigenspace_iff.mpr; rw [← op_col]; exact ha
  · rintro ⟨c, hc⟩
    have h := hc.apply_eq_smul; rw [← op_col] at h
    have he := inner_frameOperator_apply_self (𝕜 := ℂ) (cols Z) (cols Z j)
    rw [h, inner_smul_left, inner_self_eq_norm_sq_to_K, hu] at he
    change conj c * (1 : ℂ) ^ 2 = ((_ : ℝ) : ℂ) at he
    rw [one_pow, mul_one] at he
    have hr : c.im = 0 := by
      simpa only [Complex.conj_im, Complex.ofReal_im, neg_eq_zero] using congrArg Complex.im he
    have hc' : c = (c.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hr)
    refine ⟨c.re, ?_⟩; rw [h]; exact congrArg (fun b : ℂ ↦ b • cols Z j) hc'

end MathlibExt.Analysis.InnerProductSpace.FiniteFrame
