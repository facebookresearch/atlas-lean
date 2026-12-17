/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Symmetric normalization of a strictly positive matrix

For a real square matrix `H` with row sums `d x = ∑_y H x y`, the *symmetric normalization*

`N x y = d(x)^{-1/2} H x y d(y)^{-1/2}`,

that is `N = D^{-1/2} H D^{-1/2}` with `D = diag d`, is the symmetric form of the random-walk
matrix `K = D^{-1} H` used by diffusion maps: `N = D^{1/2} K D^{-1/2}`. When every entry of `H` is
positive, `K` is a row-stochastic matrix with positive entries, so its real eigenvalues behave
as the Perron–Frobenius theorem predicts. This file proves that dichotomy by the elementary
maximum-coordinate argument and transfers it to `N`.

## Main definitions

* `Matrix.symmetricNormalization H`: the matrix `d(x)^{-1/2} H x y d(y)^{-1/2}`.
* `Matrix.sqrtRowSumUnit H`: the vector `x ↦ √(d x) / √(∑_y d y)`, the Euclidean normalization
  of `(√(d x))_x`.

## Main results

* `Matrix.eq_one_and_forall_eq_or_abs_lt_one`: a real eigenvector `w ≠ 0` of a row-stochastic
  matrix with positive entries either has eigenvalue `1` and constant coordinates, or has an
  eigenvalue of modulus `< 1`.
* `Matrix.symmetricNormalization_pos`, `Matrix.isSymm_symmetricNormalization`: for `H` with
  positive entries, `N` has positive entries, and it is symmetric when `H` is.
* `Matrix.symmetricNormalization_mulVec_sqrtRowSumUnit`, `Matrix.sqrtRowSumUnit_dotProduct_self`:
  for `H` with positive entries, the unit vector `√d / ‖√d‖₂` is fixed by `N`.
* `Matrix.eq_smul_sqrtRowSumUnit_or_abs_lt_one`: for `H` with positive entries, every real
  eigenvector `v ≠ 0` of `N` is a multiple of `√d / ‖√d‖₂`, with eigenvalue `1`, or has an
  eigenvalue of modulus `< 1`. So the eigenvalue `1` is simple and every other real eigenvalue
  lies in `(-1, 1)`.

## References

* X. Sun, J. Zhang, Q. Nie, *Inferring latent temporal progression and regulatory networks from
  cross-sectional transcriptomic data of cancer samples*, PLoS Computational Biology 17(3)
  (2021), e1008379, Methods, Eqs. (5)–(7), where `N` is the symmetric transition matrix of a
  diffusion map. DOI 10.1371/journal.pcbi.1008379, PMCID PMC7968745.
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-! ### Row-stochastic matrices with positive entries -/

/-- **Real eigenvalues of a row-stochastic matrix with positive entries.** Let `K` be a real
square matrix with positive entries `K i j > 0` whose rows sum to one, `∑_j K i j = 1`. If
`K w = μ w` for a real number `μ` and a real vector `w ≠ 0`, then either `μ = 1` and all
coordinates of `w` are equal, or `|μ| < 1`.

At a coordinate `x` where `|w x|` is largest, `|μ| |w x| = |∑_j K x j w j| ≤ |w x|`, and equality
forces every `w j` to equal `μ w x`, because all weights `K x j` are positive. -/
theorem eq_one_and_forall_eq_or_abs_lt_one {K : Matrix ι ι ℝ} (hpos : ∀ i j, 0 < K i j)
    (hsum : ∀ i, ∑ j, K i j = 1) {μ : ℝ} {w : ι → ℝ} (hw : K *ᵥ w = μ • w) (hw0 : w ≠ 0) :
    (μ = 1 ∧ ∀ i j, w i = w j) ∨ |μ| < 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    exact hw0 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  obtain ⟨x, -, hx⟩ := univ.exists_max_image (fun i => |w i|) ⟨i₀, mem_univ _⟩
  have hle (j : ι) : |w j| ≤ |w x| := hx j (mem_univ _)
  have hm : 0 < |w x| := (abs_pos.2 hi₀).trans_le (hle i₀)
  have hrow : μ * w x = ∑ j, K x j * w j := by
    simpa [mulVec, dotProduct, eq_comm] using congrFun hw x
  rcases lt_or_ge |μ| 1 with hμ | hμ
  · exact Or.inr hμ
  left
  set c := μ * w x with hc
  have hcabs : |w x| ≤ |c| := by
    rw [hc, abs_mul]
    nlinarith [abs_nonneg (w x)]
  -- Every coordinate equals `c`: the weighted average `c` of the `w j` has modulus at least the
  -- largest modulus of a coordinate.
  have key : ∀ j, w j = c := by
    rcases le_or_gt 0 c with hc0 | hc0
    · have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤ K x j * (|w x| - w j) := fun j _ =>
        mul_nonneg (hpos x j).le (by linarith [le_abs_self (w j), hle j])
      have hs : ∑ j, K x j * (|w x| - w j) = |w x| - c := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum x, one_mul, hrow]
      have hc' : c = |w x| := by
        rw [abs_of_nonneg hc0] at hcabs
        linarith [sum_nonneg hnn]
      have h0 : ∑ j, K x j * (|w x| - w j) = 0 := by rw [hs, hc', sub_self]
      intro j
      have := (sum_eq_zero_iff_of_nonneg hnn).1 h0 j (mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hpos x j).ne'
      · linarith
    · have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤ K x j * (|w x| + w j) := fun j _ =>
        mul_nonneg (hpos x j).le (by linarith [neg_abs_le (w j), hle j])
      have hs : ∑ j, K x j * (|w x| + w j) = |w x| + c := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hsum x, one_mul, hrow]
      have hc' : c = -|w x| := by
        rw [abs_of_neg hc0] at hcabs
        linarith [sum_nonneg hnn]
      have h0 : ∑ j, K x j * (|w x| + w j) = 0 := by rw [hs, hc', add_neg_cancel]
      intro j
      have := (sum_eq_zero_iff_of_nonneg hnn).1 h0 j (mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hpos x j).ne'
      · linarith
  have hc0 : c ≠ 0 := fun h => by rw [h, abs_zero] at hcabs; linarith
  refine ⟨?_, fun i j => by rw [key i, key j]⟩
  have : c = μ * c := by
    calc c = μ * w x := hc
      _ = μ * c := by rw [key x]
  exact (mul_eq_right₀ hc0).1 this.symm

/-! ### The symmetric normalization -/

/-- **Symmetric normalization by row sums.** For a real square matrix `H` with row sums
`d x = ∑_y H x y`, the matrix with entries `N x y = d(x)^{-1/2} H x y d(y)^{-1/2}`, that is
`D^{-1/2} H D^{-1/2}` with `D = diag d`. It is intended for row sums `d x > 0`; with Lean's
conventions `√t = 0` for `t ≤ 0` and `0⁻¹ = 0`, a row or column whose sum is not positive is
zero. -/
noncomputable def symmetricNormalization (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  of fun x y => (√(∑ z, H x z))⁻¹ * H x y * (√(∑ z, H y z))⁻¹

@[simp]
theorem symmetricNormalization_apply (H : Matrix ι ι ℝ) (x y : ι) :
    symmetricNormalization H x y = (√(∑ z, H x z))⁻¹ * H x y * (√(∑ z, H y z))⁻¹ :=
  rfl

theorem sum_row_pos {H : Matrix ι ι ℝ} (hH : ∀ x y, 0 < H x y) (x : ι) : 0 < ∑ z, H x z :=
  sum_pos (fun z _ => hH x z) ⟨x, mem_univ _⟩

/-- For a matrix `H` with positive entries, the symmetric normalization
`d(x)^{-1/2} H x y d(y)^{-1/2}` has positive entries. -/
theorem symmetricNormalization_pos {H : Matrix ι ι ℝ} (hH : ∀ x y, 0 < H x y) (x y : ι) :
    0 < symmetricNormalization H x y := by
  have hx := Real.sqrt_pos.2 (sum_row_pos hH x)
  have hy := Real.sqrt_pos.2 (sum_row_pos hH y)
  rw [symmetricNormalization_apply]
  have := hH x y
  positivity

/-- The symmetric normalization of a symmetric matrix is symmetric. -/
theorem isSymm_symmetricNormalization {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    (symmetricNormalization H).IsSymm := by
  refine IsSymm.ext fun x y => ?_
  simp only [symmetricNormalization_apply, hH.apply x y]
  ring

/-- The symmetric normalization of a real symmetric matrix is Hermitian. -/
theorem isHermitian_symmetricNormalization {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    (symmetricNormalization H).IsHermitian :=
  isHermitian_iff_isSymm.2 (isSymm_symmetricNormalization hH)

/-- **The square-root row-sum vector, normalized.** For a real square matrix `H` with row sums
`d x = ∑_y H x y`, the vector `x ↦ √(d x) / √(∑_y d y)`. When every `d x ≥ 0` this is
`√d / ‖√d‖₂`, since `‖√d‖₂² = ∑_y d y`. -/
noncomputable def sqrtRowSumUnit (H : Matrix ι ι ℝ) : ι → ℝ :=
  fun x => √(∑ z, H x z) / √(∑ y, ∑ z, H y z)

/-- For a matrix `H` with positive entries over a nonempty index type `ι`, `√d / ‖√d‖₂` is a unit
vector: the sum of the squares of its coordinates is one. -/
theorem sqrtRowSumUnit_dotProduct_self [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : ∀ x y, 0 < H x y) : sqrtRowSumUnit H ⬝ᵥ sqrtRowSumUnit H = 1 := by
  have htot : 0 < ∑ y, ∑ z, H y z := sum_pos (fun y _ => sum_row_pos hH y) univ_nonempty
  simp only [dotProduct, sqrtRowSumUnit, div_mul_div_comm,
    Real.mul_self_sqrt (sum_row_pos hH _).le, Real.mul_self_sqrt htot.le, ← sum_div]
  exact div_self htot.ne'

/-- For a matrix `H` with positive entries, the vector `(√(d x))_x` of square roots of the row
sums is fixed by the symmetric normalization: `∑_y d(x)^{-1/2} H x y d(y)^{-1/2} √(d y) = √(d x)`.
-/
theorem symmetricNormalization_mulVec_sqrt {H : Matrix ι ι ℝ} (hH : ∀ x y, 0 < H x y) :
    symmetricNormalization H *ᵥ (fun x => √(∑ z, H x z)) = fun x => √(∑ z, H x z) := by
  funext x
  have hy (y : ι) : (√(∑ z, H y z))⁻¹ * √(∑ z, H y z) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.2 (sum_row_pos hH y)).ne'
  have hx : (√(∑ z, H x z))⁻¹ * ∑ z, H x z = √(∑ z, H x z) := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  simp only [mulVec, dotProduct, symmetricNormalization_apply, mul_assoc, hy, mul_one,
    ← mul_sum, hx]

/-- For a matrix `H` with positive entries, the unit vector `√d / ‖√d‖₂` is fixed by the
symmetric normalization: it is a unit eigenvector for the eigenvalue `1`. -/
theorem symmetricNormalization_mulVec_sqrtRowSumUnit {H : Matrix ι ι ℝ}
    (hH : ∀ x y, 0 < H x y) :
    symmetricNormalization H *ᵥ sqrtRowSumUnit H = sqrtRowSumUnit H := by
  have h : sqrtRowSumUnit H = (√(∑ y, ∑ z, H y z))⁻¹ • fun x => √(∑ z, H x z) := by
    funext x
    simp [sqrtRowSumUnit, div_eq_inv_mul]
  rw [h, mulVec_smul, symmetricNormalization_mulVec_sqrt hH]

/-- **The eigenvalue `1` of the symmetric normalization is simple and dominant.** Let `H` be a
real square matrix with positive entries and row sums `d x = ∑_y H x y`, and let
`N = D^{-1/2} H D^{-1/2}` be its symmetric normalization. If `N v = μ v` for a real number `μ`
and a real vector `v ≠ 0`, then either `μ = 1` and `v = c • (√(d x))_x` for some real `c`, or
`|μ| < 1`.

Indeed `w = D^{-1/2} v` satisfies `K w = μ w` for the row-stochastic matrix
`K = D^{-1} H` with positive entries (`eq_one_and_forall_eq_or_abs_lt_one`). -/
theorem eq_one_and_eq_smul_sqrt_or_abs_lt_one {H : Matrix ι ι ℝ} (hH : ∀ x y, 0 < H x y)
    {μ : ℝ} {v : ι → ℝ} (hv : symmetricNormalization H *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    (μ = 1 ∧ ∃ c : ℝ, v = c • fun x => √(∑ z, H x z)) ∨ |μ| < 1 := by
  classical
  have hd0 (x : ι) : 0 < ∑ z, H x z := sum_row_pos hH x
  have hs0 (x : ι) : 0 < √(∑ z, H x z) := Real.sqrt_pos.2 (hd0 x)
  let K : Matrix ι ι ℝ := of fun x y => H x y / ∑ z, H x z
  let w : ι → ℝ := fun x => v x / √(∑ z, H x z)
  have hKpos (x y : ι) : 0 < K x y := div_pos (hH x y) (hd0 x)
  have hKsum (x : ι) : ∑ y, K x y = 1 := by
    simp only [K, of_apply, ← sum_div]
    exact div_self (hd0 x).ne'
  have hKw : K *ᵥ w = μ • w := by
    funext x
    have hx := congrFun hv x
    simp only [mulVec, dotProduct, symmetricNormalization_apply, Pi.smul_apply,
      smul_eq_mul] at hx
    simp only [mulVec, dotProduct, K, w, of_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (√(∑ z, H x z))⁻¹ * (√(∑ z, H x z))⁻¹ = (∑ z, H x z)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (hd0 x).le]
    have e (y : ι) : H x y / (∑ z, H x z) * (v y / √(∑ z, H y z)) =
        (√(∑ z, H x z))⁻¹ * ((√(∑ z, H x z))⁻¹ * H x y * (√(∑ z, H y z))⁻¹ * v y) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h2]
      ring
    simp only [e, ← mul_sum, hx]
    rw [div_eq_inv_mul]
    ring
  have hw0 : w ≠ 0 := by
    intro h
    apply hv0
    funext x
    have := congrFun h x
    simp only [w, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 (hs0 x).ne'
  rcases eq_one_and_forall_eq_or_abs_lt_one hKpos hKsum hKw hw0 with ⟨hμ, hc⟩ | hμ
  · obtain ⟨x₀, -⟩ : ∃ x, x ∈ (univ : Finset ι) := by
      by_contra h
      apply hv0
      funext x
      exact absurd ⟨x, mem_univ x⟩ h
    refine Or.inl ⟨hμ, w x₀, funext fun x => ?_⟩
    have : v x = w x * √(∑ z, H x z) := by
      simp only [w]
      field_simp [(hs0 x).ne']
    rw [this, hc x x₀]
    rfl
  · exact Or.inr hμ

/-- **The eigenvalue `1` of the symmetric normalization is simple and dominant**, stated with
the unit vector `ψ₀ = √d / ‖√d‖₂`. For a real square matrix `H` with positive entries, every real
eigenvector `v ≠ 0` of `N = D^{-1/2} H D^{-1/2}`, `N v = μ v`, either has `μ = 1` and
`v = c • ψ₀` for some real `c`, or has `|μ| < 1`. -/
theorem eq_smul_sqrtRowSumUnit_or_abs_lt_one {H : Matrix ι ι ℝ} (hH : ∀ x y, 0 < H x y)
    {μ : ℝ} {v : ι → ℝ} (hv : symmetricNormalization H *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    (μ = 1 ∧ ∃ c : ℝ, v = c • sqrtRowSumUnit H) ∨ |μ| < 1 := by
  rcases eq_one_and_eq_smul_sqrt_or_abs_lt_one hH hv hv0 with ⟨hμ, c, hc⟩ | hμ
  · refine Or.inl ⟨hμ, c * √(∑ y, ∑ z, H y z), ?_⟩
    have hx : ∃ x : ι, True := by
      by_contra h
      exact hv0 (funext fun x => absurd ⟨x, trivial⟩ h)
    obtain ⟨x₀, -⟩ := hx
    have htot : 0 < ∑ y, ∑ z, H y z :=
      sum_pos (fun y _ => sum_row_pos hH y) ⟨x₀, mem_univ _⟩
    rw [hc]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, sqrtRowSumUnit]
    field_simp [(Real.sqrt_pos.2 htot).ne']
  · exact Or.inr hμ

end Matrix
