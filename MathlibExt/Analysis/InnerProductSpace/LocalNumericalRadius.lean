/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A local bound from the numerical radius

After rotating the quadratic form to the real axis, its real Cartesian part controls the
centered vector and its imaginary Cartesian part contributes at most one. The same centering
term occurs on both sides, also for a subunit vector.
-/

public section

open Complex ContinuousLinearMap
open scoped ComplexConjugate

namespace MathlibExt.Analysis.InnerProductSpace.NumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma centered_sq (v x : H) (r : ℝ) (h : inner ℂ v x = (r : ℂ)) :
    ‖v - (r : ℂ) • x‖ ^ 2 = ‖v‖ ^ 2 - 2 * r ^ 2 + r ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, h, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  change _ + (|r| * ‖x‖) ^ 2 = _
  rw [mul_pow, sq_abs]; congr 1
  rw [← Complex.ofReal_mul]; change ‖v‖ ^ 2 - 2 * (r * r) = _; ring

private lemma local_real [CompleteSpace H] (T : H →L[ℂ] H) (hT : numericalRadius T ≤ 1)
    (x : H) (hx : ‖x‖ ≤ 1) (r : ℝ) (hq : inner ℂ (T x) x = (r : ℂ)) :
    ‖T x‖ ^ 2 ≤ 2 + 2 * Real.sqrt (1 - r ^ 2) := by
  let A := cartesianRealPart T
  let B := cartesianImagPart T
  let y := A x - (r : ℂ) • x
  have ca : ‖A x‖ ≤ 1 := (A.le_opNorm x).trans (by
    simpa using mul_le_mul ((norm_cartesianRealPart_le_numericalRadius T).trans hT) hx
      (norm_nonneg x) zero_le_one)
  have cb : ‖B x‖ ≤ 1 := (B.le_opNorm x).trans (by
    simpa using mul_le_mul ((norm_cartesianImagPart_le_numericalRadius T).trans hT) hx
      (norm_nonneg x) zero_le_one)
  have hA : inner ℂ (A x) x = (r : ℂ) := by
    rw [quadForm_cartesianRealPart, hq]; rfl
  have py := centered_sq (A x) x r hA
  change ‖y‖ ^ 2 = _ at py
  have yb : ‖y‖ ≤ Real.sqrt (1 - r ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [py, pow_le_pow_left₀ (norm_nonneg _) ca 2,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg r)]
  have sum : T x - (r : ℂ) • x = y + I • B x := by
    have dec := congrArg (fun D : H →L[ℂ] H ↦ D x) (cartesian_decomposition T)
    change T x = A x + I • B x at dec; rw [dec]; dsimp [y]; abel
  have tri : ‖T x - (r : ℂ) • x‖ ≤ ‖y‖ + ‖B x‖ := by
    rw [sum]; simpa [norm_smul] using norm_add_le y (I • B x)
  have cross : ‖y‖ * ‖B x‖ ≤ Real.sqrt (1 - r ^ 2) :=
    (mul_le_mul_of_nonneg_left cb (norm_nonneg y)).trans (by simpa using yb)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2, centered_sq (T x) x r hq, py,
    pow_le_pow_left₀ (norm_nonneg _) ca 2, pow_le_pow_left₀ (norm_nonneg _) cb 2, cross]

/-- **Local numerical-radius bound of Klaja, Mashreghi and Ransford.**
Let $T$ act on a finite-dimensional complex inner product space with numerical radius
$w(T)\le1$.
For every $x$ with $\|x\|\le1$,
$\|Tx\|^2\le2+2\sqrt{1-|\langle Tx,x\rangle|^2}$.
The bound improves on $\|Tx\|^2\le4$ whenever the quadratic form is nonzero.

Source: H. Klaja, J. Mashreghi and T. Ransford, *On mapping theorems for numerical range*,
Proceedings of the American Mathematical Society 144(7) (2016), 3009–3018,
doi:10.1090/proc/12955; read in arXiv:1510.08132v1, §3, Theorem 3.1, (3.1), p. 4
(https://arxiv.org/pdf/1510.08132v1). We take the finite-dimensional case of their
complex Hilbert space theorem. -/
theorem norm_apply_sq_le_of_numericalRadius_le_one [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) (hT : numericalRadius T ≤ 1)
    (x : H) (hx : ‖x‖ ≤ 1) : ‖T x‖ ^ 2 ≤ 2 + 2 * Real.sqrt (1 - ‖inner ℂ (T x) x‖ ^ 2) := by
  let _ : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let q := inner ℂ (T x) x
  by_cases hq : q = 0
  · simpa [q, hq] using local_real T hT x hx 0 (by simpa using hq)
  let a := q / (‖q‖ : ℂ)
  have ha : ‖a‖ = 1 := by simp [a, hq]
  let S := a • T
  have hs : numericalRadius S ≤ 1 := numericalRadius_le zero_le_one fun v hv ↦ by
    change ‖inner ℂ (a • T v) v‖ ≤ 1
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, ha, one_mul]
    exact (le_numericalRadius hv).trans hT
  have val : inner ℂ (S x) x = (‖q‖ : ℂ) := by
    change inner ℂ (a • T x) x = _; rw [inner_smul_left]
    change conj (q / (‖q‖ : ℂ)) * q = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; field_simp [hq]
  have bound := local_real S hs x hx ‖q‖ val
  change ‖a • T x‖ ^ 2 ≤ _ at bound; simpa only [norm_smul, ha, one_mul] using bound

end MathlibExt.Analysis.InnerProductSpace.NumericalRadius
