/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The commutator bound for real symmetric matrices

This is the DDVV inequality, Conjecture 2 in Zhiqin Lu,
*Proof of the Normal Scalar Curvature Conjecture* (arXiv:0711.3510v1).
The proof is adapted from a prior formalization in `FormalizedPapers/LinearAlgebra/Lu2007/DDVVMatrixInequality.lean`.
-/

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Matrix

private noncomputable abbrev sqNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := ‖A‖ ^ 2

private lemma sqNorm_eq_sum {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    sqNorm A = ∑ i, ∑ j, A i j ^ 2 := by
  change ‖A‖ ^ (2 : ℕ) = _
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

namespace SymmetricCommutatorProof

private lemma sum_sq_subset {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, x i ^ 2 ≤ ∑ i, x i ^ 2 := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => sq_nonneg (x i))

private lemma two_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    x i ^ 2 + x j ^ 2 ≤ ∑ k, x k ^ 2 := by
  classical
  simpa [hij] using sum_sq_subset x {i, j}

private lemma four_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {i j k l : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    x i ^ 2 + x j ^ 2 + x k ^ 2 + x l ^ 2 ≤ ∑ a, x a ^ 2 := by
  classical
  have h := sum_sq_subset x {i, j, k, l}
  simpa [hij, hik, hil, hjk, hjl, hkl, add_assoc] using h

private lemma coord_bounds {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (i : ι) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have hi : x i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
  constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]

private lemma large_gap_sign {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1)
    {i j : ι} (h : 1 < x i - x j) : 0 < x i ∧ x j < 0 := by
  have hi := coord_bounds x hx i
  have hj := coord_bounds x hx j
  constructor <;> linarith

private lemma large_gaps_meet {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1)
    {i j k l : ι} (hij : 1 < x i - x j) (hkl : 1 < x k - x l) :
    i = k ∨ j = l := by
  classical
  by_contra hn
  push Not at hn
  have hs := large_gap_sign x hx hij
  have ht := large_gap_sign x hx hkl
  have hij' : i ≠ j := by intro h; subst j; linarith
  have hkl' : k ≠ l := by intro h; subst l; linarith
  have hil : i ≠ l := by intro h; subst l; linarith
  have hjk : j ≠ k := by intro h; subst k; linarith
  have hfour := (four_sq_le x hij' hn.1 hil hjk hn.2 hkl').trans hx
  have h1 : 1 < (x i - x j) ^ 2 := by nlinarith
  have h2 : 1 < (x k - x l) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (x i + x j), sq_nonneg (x k + x l)]

private lemma gap_star {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1)
    {a b : ι} (hab : 1 < x a - x b) :
    ∃ c : ι, ∀ i j, 1 < (x i - x j) ^ 2 → i = c ∨ j = c := by
  classical
  have horiented : (∀ i j, 1 < x i - x j → i = a) ∨
      (∀ i j, 1 < x i - x j → j = b) := by
    by_cases h : ∀ i j, 1 < x i - x j → i = a
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨k, l, hkl, hka⟩ := h
      have hlb : l = b := (large_gaps_meet x hx hkl hab).resolve_left hka
      subst l
      intro i j hij
      rcases large_gaps_meet x hx hij hab with hia | hjb
      · rcases large_gaps_meet x hx hij hkl with hik | hjb
        · exact False.elim (hka (hik.symm.trans hia))
        · exact hjb
      · exact hjb
  rcases horiented with ha | hb
  · refine ⟨a, fun i j hij => ?_⟩
    by_cases h : 1 < x i - x j
    · exact Or.inl (ha i j h)
    · have h' : 1 < x j - x i := by nlinarith
      exact Or.inr (ha j i h')
  · refine ⟨b, fun i j hij => ?_⟩
    by_cases h : 1 < x i - x j
    · exact Or.inr (hb i j h)
    · have h' : 1 < x j - x i := by nlinarith
      exact Or.inl (hb j i h')

private lemma star_excess_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) (c : ι) :
    ∑ i, max ((x i - x c) ^ 2 - 1) 0 ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun i => 1 < (x i - x c) ^ 2)
  have hc : c ∉ s := by simp [s]
  have hnorm : x c ^ 2 + ∑ i ∈ s, x i ^ 2 ≤ 1 := by
    have h := (sum_sq_subset x (insert c s)).trans hx
    rwa [Finset.sum_insert hc] at h
  have hcs : (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hstar : ∑ i ∈ s, (x i - x c) ^ 2 ≤ (s.card : ℝ) + 1 := by
    have hid : (∑ i ∈ s, (x i - x c) ^ 2) =
        (∑ i ∈ s, x i ^ 2) - 2 * x c * (∑ i ∈ s, x i) +
          (s.card : ℝ) * x c ^ 2 := by
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      simp_rw [show ∀ i, 2 * x i * x c = (2 * x c) * x i by intro i; ring]
      rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hnorm
      (show 0 ≤ (s.card : ℝ) + 1 by positivity)
    nlinarith [sq_nonneg (x c + ∑ i ∈ s, x i)]
  have heq : (∑ i, max ((x i - x c) ^ 2 - 1) 0) =
      (∑ i ∈ s, (x i - x c) ^ 2) - (s.card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · calc
        (∑ i ∈ s, max ((x i - x c) ^ 2 - 1) 0) =
            ∑ i ∈ s, ((x i - x c) ^ 2 - 1) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : 1 < (x i - x c) ^ 2 := (Finset.mem_filter.mp hi).2
              exact max_eq_left (by linarith)
        _ = _ := by simp [Finset.sum_sub_distrib]
    · intro i hi his
      have hi' : (x i - x c) ^ 2 ≤ 1 := by
        by_contra h
        exact his (Finset.mem_filter.mpr ⟨hi, lt_of_not_ge h⟩)
      exact max_eq_right (by linarith)
  rw [heq]
  linarith

private lemma gap_excess_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∑ i, x i ^ 2 ≤ 1) :
    ∑ i, ∑ j, max ((x i - x j) ^ 2 - 1) 0 ≤ 2 := by
  classical
  by_cases h : ∃ a b, 1 < x a - x b
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨c, hc⟩ := gap_star x hx hab
    have hp (i j : ι) : max ((x i - x j) ^ 2 - 1) 0 ≤
        (if i = c then max ((x c - x j) ^ 2 - 1) 0 else 0) +
        (if j = c then max ((x i - x c) ^ 2 - 1) 0 else 0) := by
      by_cases hi : i = c
      · subst i
        by_cases hj : j = c <;> simp [hj]
      · by_cases hj : j = c
        · subst j; simp [hi]
        · have hh : (x i - x j) ^ 2 ≤ 1 := by
            by_contra hh
            exact (hc i j (lt_of_not_ge hh)).elim hi hj
          simp [hi, hj, max_eq_right (show (x i - x j) ^ 2 - 1 ≤ 0 by linarith)]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hp i j))
    have heq : (∑ i, ∑ j,
        ((if i = c then max ((x c - x j) ^ 2 - 1) 0 else 0) +
        (if j = c then max ((x i - x c) ^ 2 - 1) 0 else 0))) =
        2 * ∑ i, max ((x i - x c) ^ 2 - 1) 0 := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j =>
        if i = c then max ((x c - x j) ^ 2 - 1) 0 else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [sub_sq_comm (x c)]
      ring
    rw [heq] at hs
    linarith [star_excess_le x hx c]
  · have hz (i j : ι) : max ((x i - x j) ^ 2 - 1) 0 = 0 := by
      have h1 : x i - x j ≤ 1 := by
        by_contra hh
        exact h ⟨i, j, lt_of_not_ge hh⟩
      have h2 : x j - x i ≤ 1 := by
        by_contra hh
        exact h ⟨j, i, lt_of_not_ge hh⟩
      apply max_eq_right
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    simp_rw [hz]
    simp

private def hsInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

private lemma hsInner_comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : hsInner A B = hsInner B A := by
  simp only [hsInner, mul_comm]

private lemma hsInner_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : hsInner A A = sqNorm A := by
  rw [sqNorm_eq_sum]
  simp only [hsInner, pow_two]

private lemma hsInner_smul_left {ι : Type*} [Fintype ι] (a : ℝ) (A B : Matrix ι ι ℝ) :
    hsInner (a • A) B = a * hsInner A B := by
  simp only [hsInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma hsInner_smul_right {ι : Type*} [Fintype ι] (a : ℝ) (A B : Matrix ι ι ℝ) :
    hsInner A (a • B) = a * hsInner A B := by
  rw [hsInner_comm, hsInner_smul_left, hsInner_comm B A]

private lemma hsInner_sum_left {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℝ)
    (B : Matrix ι ι ℝ) : hsInner (∑ r ∈ s, A r) B = ∑ r ∈ s, hsInner (A r) B := by
  simp only [hsInner, Matrix.sum_apply, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]

private lemma hsInner_sum_right {ι : Type*} [Fintype ι] {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℝ)
    (B : κ → Matrix ι ι ℝ) : hsInner A (∑ r ∈ s, B r) = ∑ r ∈ s, hsInner A (B r) := by
  rw [hsInner_comm, hsInner_sum_left]
  simp only [hsInner_comm]

private lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : 0 ≤ sqNorm A := by
  exact sq_nonneg _

private lemma sqNorm_smul {ι : Type*} [Fintype ι] (a : ℝ) (A : Matrix ι ι ℝ) :
    sqNorm (a • A) = a ^ 2 * sqNorm A := by
  rw [← hsInner_self, hsInner_smul_left, hsInner_smul_right, hsInner_self]
  ring

private lemma sqNorm_zero {ι : Type*} [Fintype ι] : sqNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [sqNorm]

private lemma sqNorm_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (h : sqNorm A = 0) : A = 0 := by
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

private lemma hsInner_trace {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : hsInner A B = (Aᵀ * B).trace := by
  simp only [hsInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma unitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) :
    (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.mul_star_self_of_mem U.prop

private def conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (U : Matrix ι ι ℝ)ᵀ * A * (U : Matrix ι ι ℝ)

private lemma trace_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (conjugate U A).trace = A.trace := by
  unfold conjugate
  rw [Matrix.trace_mul_cycle, unitary_mul_transpose, one_mul]

private lemma conjugate_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : (conjugate U A).IsSymm := by
  unfold Matrix.IsSymm conjugate
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

private lemma conjugate_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    conjugate U (A * B) = conjugate U A * conjugate U B := by
  unfold conjugate
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix ι ι ℝ)
    (U : Matrix ι ι ℝ)ᵀ, unitary_mul_transpose, one_mul]

private lemma conjugate_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    conjugate U (A - B) = conjugate U A - conjugate U B := by
  simp [conjugate, Matrix.mul_sub, Matrix.sub_mul]

private lemma conjugate_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    hsInner (conjugate U A) (conjugate U B) = hsInner A B := by
  rw [hsInner_trace, hsInner_trace]
  have ht : (conjugate U A)ᵀ = conjugate U Aᵀ := by
    simp [conjugate, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [ht, ← conjugate_mul, trace_conjugate]

private lemma conjugate_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    sqNorm (conjugate U A) = sqNorm A := by
  simpa only [hsInner_self] using conjugate_inner U A A

private def comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ := A * B - B * A

private lemma comm_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : comm A A = 0 := sub_self _

private lemma comm_swap {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : comm A B = - comm B A := by
  simp [comm]

private lemma comm_smul_left {ι : Type*} [Fintype ι] (a : ℝ) (A B : Matrix ι ι ℝ) :
    comm (a • A) B = a • comm A B := by
  simp [comm, smul_sub]

private lemma comm_smul_right {ι : Type*} [Fintype ι] (a : ℝ) (A B : Matrix ι ι ℝ) :
    comm A (a • B) = a • comm A B := by
  simp [comm, smul_sub]

private lemma comm_norm_swap {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    sqNorm (comm A B) = sqNorm (comm B A) := by
  rw [comm_swap, show -comm B A = (-1 : ℝ) • comm B A by simp, sqNorm_smul]
  ring

private lemma conjugate_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    comm (conjugate U A) (conjugate U B) = conjugate U (comm A B) := by
  simp only [comm, conjugate_sub, conjugate_mul]

private lemma diagonal_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    sqNorm (Matrix.diagonal d) = ∑ i, d i ^ 2 := by
  simp [sqNorm_eq_sum, Matrix.diagonal_apply]

private lemma comm_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (B : Matrix ι ι ℝ) (i j : ι) :
    comm (Matrix.diagonal d) B i j = (d i - d j) * B i j := by
  simp [comm, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma diagonalize {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix.unitaryGroup ι ℝ) (d : ι → ℝ),
      conjugate U A = Matrix.diagonal d := by
  let h : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_⟩
  simpa only [conjugate, Unitary.conjStarAlgAut_star_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      h.conjStarAlgAut_star_eigenvectorUnitary

private lemma sqNorm_combo {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (B : κ → Matrix ι ι ℝ)
    (hB : ∀ r s, r ≠ s → hsInner (B r) (B s) = 0) (a : κ → ℝ) :
    sqNorm (∑ r, a r • B r) = ∑ r, a r ^ 2 * sqNorm (B r) := by
  rw [← hsInner_self, hsInner_sum_left]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hsInner_sum_right]
  simp only [hsInner_smul_left, hsInner_smul_right]
  rw [Finset.sum_eq_single r]
  · rw [hsInner_self]
    ring
  · intro s hs hsr
    rw [hB r s (Ne.symm hsr)]
    ring
  · simp

private lemma symmetric_coordinate_bound {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (B : κ → Matrix ι ι ℝ)
    (hSym : ∀ r, (B r).IsSymm) (hNorm : ∀ r, sqNorm (B r) ≤ 1)
    (hOrth : ∀ r s, r ≠ s → hsInner (B r) (B s) = 0)
    {i j : ι} (hij : i ≠ j) : 2 * (∑ r, B r i j ^ 2) ≤ 1 := by
  classical
  let v : Matrix ι ι ℝ := ∑ r, (B r i j) • B r
  let R : ℝ := ∑ r, B r i j ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg (fun r _ => sq_nonneg _)
  have hn : sqNorm v ≤ R := by
    rw [sqNorm_combo B hOrth]
    exact Finset.sum_le_sum (fun r _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hNorm r) (sq_nonneg _))
  have hvij : v i j = R := by
    simp only [v, R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
  have hvji : v j i = R := by
    simp only [v, R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      fun r => (hSym r).apply i j, pow_two]
  have hp : (i, j) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
  have hh := two_sq_le (fun p : ι × ι => v p.1 p.2) hp
  rw [Fintype.sum_prod_type] at hh
  change v i j ^ 2 + v j i ^ 2 ≤ ∑ i, ∑ j, v i j ^ 2 at hh
  rw [← sqNorm_eq_sum] at hh
  rw [hvij, hvji] at hh
  change 2 * R ≤ 1
  nlinarith

private lemma comm_diagonal_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (B : Matrix ι ι ℝ) :
    sqNorm (comm (Matrix.diagonal d) B) ≤ sqNorm B +
      ∑ i, ∑ j, max ((d i - d j) ^ 2 - 1) 0 * B i j ^ 2 := by
  simp only [sqNorm_eq_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [comm_diagonal, mul_pow]
  have he := le_max_left ((d i - d j) ^ 2 - 1) (0 : ℝ)
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg (B i j))
  nlinarith

private lemma diagonal_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    (d : ι → ℝ) (hd : ∑ i, d i ^ 2 ≤ 1)
    (B : κ → Matrix ι ι ℝ)
    (hSym : ∀ r, (B r).IsSymm) (hNorm : ∀ r, sqNorm (B r) ≤ 1)
    (hOrth : ∀ r s, r ≠ s → hsInner (B r) (B s) = 0) :
    ∑ r, max (sqNorm (comm (Matrix.diagonal d) (B r)) - 1) 0 ≤ 1 := by
  let e := fun i j => max ((d i - d j) ^ 2 - 1) 0
  have he (i j : ι) : 0 ≤ e i j := le_max_right _ _
  have hrow (r : κ) : max (sqNorm (comm (Matrix.diagonal d) (B r)) - 1) 0 ≤
      ∑ i, ∑ j, e i j * B r i j ^ 2 := by
    apply max_le
    · have h := comm_diagonal_bound d (B r)
      have hn := hNorm r
      change sqNorm (comm (Matrix.diagonal d) (B r)) - 1 ≤
        ∑ i, ∑ j, max ((d i - d j) ^ 2 - 1) 0 * B r i j ^ 2
      linarith
    · exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => mul_nonneg (he i j) (sq_nonneg _)))
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset κ)) => hrow r)
  have hswap : (∑ r, ∑ i, ∑ j, e i j * B r i j ^ 2) =
      ∑ i, ∑ j, e i j * (∑ r, B r i j ^ 2) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ι))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ι))]
    simp only [Finset.mul_sum]
  rw [hswap] at hsum
  have hcoord (i j : ι) : e i j * (∑ r, B r i j ^ 2) ≤ e i j / 2 := by
    by_cases hij : i = j
    · subst j; simp [e]
    · have hh := symmetric_coordinate_bound B hSym hNorm hOrth hij
      have hm := mul_le_mul_of_nonneg_left hh (he i j)
      nlinarith
  have hfin := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hcoord i j))
  have hg := gap_excess_le d hd
  have heq : (∑ i, ∑ j, e i j / 2) = (∑ i, ∑ j, e i j) / 2 := by
    simp only [Finset.sum_div]
  rw [heq] at hfin
  change (∑ i, ∑ j, e i j) ≤ 2 at hg
  linarith

private lemma row_excess_bound {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (B : κ → Matrix ι ι ℝ)
    (hSym : ∀ r, (B r).IsSymm) (hNorm : ∀ r, sqNorm (B r) ≤ 1)
    (hOrth : ∀ r s, r ≠ s → hsInner (B r) (B s) = 0) (a : κ) :
    ∑ r, max (sqNorm (comm (B a) (B r)) - 1) 0 ≤ 1 := by
  classical
  obtain ⟨U, d, hdiag⟩ := diagonalize (hSym a)
  have hd : ∑ i, d i ^ 2 ≤ 1 := by
    rw [← diagonal_norm, ← hdiag, conjugate_norm]
    exact hNorm a
  have h := diagonal_row_bound d hd (fun r => conjugate U (B r))
    (fun r => conjugate_symm U (hSym r))
    (fun r => by rw [conjugate_norm]; exact hNorm r)
    (fun r s hrs => by rw [conjugate_inner]; exact hOrth r s hrs)
  rw [← hdiag] at h
  simpa only [conjugate_comm, conjugate_norm] using h

private lemma symmetric_row_bound {κ : Type*} [Fintype κ] (σ : κ → κ → ℝ)
    (hSym : ∀ i j, σ i j = σ j i) (hDiag : ∀ i, σ i i = 0)
    (hRow : ∀ i, ∑ j, max (σ i j - 1) 0 ≤ 1)
    (x : κ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, ∑ j, σ i j * x i * x j ≤ (∑ i, x i) ^ 2 := by
  classical
  let e := fun i j => max (σ i j - 1) 0
  have he (i j : κ) : 0 ≤ e i j := le_max_right _ _
  have hes (i j : κ) : e i j = e j i := by simp only [e, hSym i j]
  have hterm (i j : κ) : σ i j * x i * x j ≤
      (if i = j then 0 else x i * x j) + e i j * x i * x j := by
    by_cases hij : i = j
    · subst j; simp [e, hDiag]
    · simp only [hij, ite_false]
      have hh := mul_le_mul_of_nonneg_right (le_max_left (σ i j - 1) (0 : ℝ))
        (mul_nonneg (hx i) (hx j))
      change σ i j * x i * x j ≤ x i * x j + max (σ i j - 1) 0 * x i * x j
      nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset κ)) => hterm i j))
  simp only [Finset.sum_add_distrib] at hsum
  have hbase : (∑ i, ∑ j, if i = j then 0 else x i * x j) =
      (∑ i, x i) ^ 2 - ∑ i, x i ^ 2 := by
    have hp (i j : κ) : (if i = j then 0 else x i * x j) =
        x i * x j - (if j = i then x i ^ 2 else 0) := by
      by_cases h : i = j <;> simp [h, eq_comm, pow_two]
    simp_rw [hp, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have hquad : 2 * (∑ i, ∑ j, e i j * x i * x j) ≤
      2 * (∑ i, x i ^ 2) := by
    have hp (i j : κ) : 2 * (e i j * x i * x j) ≤
        e i j * x i ^ 2 + e i j * x j ^ 2 := by
      have hh := mul_nonneg (he i j) (sq_nonneg (x i - x j))
      nlinarith
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset κ)) => hp i j))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    have heq : (∑ i, ∑ j, e i j * x j ^ 2) = ∑ i, ∑ j, e i j * x i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hes]
    rw [heq] at hh
    have hb : (∑ i, ∑ j, e i j * x i ^ 2) ≤ ∑ i, x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)
    linarith
  rw [hbase] at hsum
  linarith

private lemma orthogonal_unit_bound {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (B : κ → Matrix ι ι ℝ)
    (hSym : ∀ r, (B r).IsSymm) (hNorm : ∀ r, sqNorm (B r) ≤ 1)
    (hOrth : ∀ r s, r ≠ s → hsInner (B r) (B s) = 0)
    (x : κ → ℝ) (hx : ∀ r, 0 ≤ x r) :
    ∑ r, ∑ s, sqNorm (comm (B r) (B s)) * x r * x s ≤ (∑ r, x r) ^ 2 := by
  classical
  apply symmetric_row_bound (fun r s => sqNorm (comm (B r) (B s)))
    (fun r s => comm_norm_swap _ _) (fun r => by rw [comm_self, sqNorm_zero])
    (row_excess_bound B hSym hNorm hOrth) x hx

private lemma normalize_matrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ∃ (a : ℝ) (B : Matrix ι ι ℝ),
      A = a • B ∧ a ^ 2 = sqNorm A ∧ sqNorm B ≤ 1 ∧
      B = a⁻¹ • A := by
  let a := ‖A‖
  have ha : a ^ 2 = sqNorm A := rfl
  by_cases hz : a = 0
  · have hA : A = 0 := sqNorm_eq_zero (by rw [← ha, hz]; ring)
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩ <;> simp [hA, sqNorm_zero]
  · refine ⟨a, a⁻¹ • A, ?_, ha, ?_, rfl⟩
    · simp [smul_smul, hz]
    · rw [sqNorm_smul, ← ha]
      have h : a⁻¹ ^ 2 * a ^ 2 = (1 : ℝ) := by
        rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
      exact h.le

private lemma orthogonal_bound {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (A : κ → Matrix ι ι ℝ)
    (hSym : ∀ r, (A r).IsSymm)
    (hOrth : ∀ r s, r ≠ s → hsInner (A r) (A s) = 0) :
    ∑ r, ∑ s, sqNorm (comm (A r) (A s)) ≤ (∑ r, sqNorm (A r)) ^ 2 := by
  classical
  choose a B hAB ha hn hB using fun r => normalize_matrix (A r)
  have hs (r : κ) : (B r).IsSymm := by rw [hB r]; exact (hSym r).smul _
  have ho (r s : κ) (hrs : r ≠ s) : hsInner (B r) (B s) = 0 := by
    rw [hB r, hB s, hsInner_smul_left, hsInner_smul_right, hOrth r s hrs]
    ring
  have h := orthogonal_unit_bound B hs hn ho (fun r => sqNorm (A r))
    (fun r => sqNorm_nonneg _)
  have heq (r s : κ) : sqNorm (comm (A r) (A s)) =
      sqNorm (comm (B r) (B s)) *
        sqNorm (A r) * sqNorm (A s) := by
    conv_lhs => rw [hAB r, hAB s]
    rw [comm_smul_left, comm_smul_right, sqNorm_smul,
      sqNorm_smul, ha r, ha s]
    ring
  simp_rw [heq]
  exact h

private def gram {ι : Type*} [Fintype ι] {κ : Type*} (A : κ → Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  fun r s => hsInner (A r) (A s)

private lemma gram_symm {ι : Type*} [Fintype ι] {κ : Type*} (A : κ → Matrix ι ι ℝ) : (gram A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro r s
  exact hsInner_comm _ _

private lemma gram_trace {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (A : κ → Matrix ι ι ℝ) :
    (gram A).trace = ∑ r, sqNorm (A r) := by
  simp only [Matrix.trace, Matrix.diag_apply, gram, hsInner_self]

private def mix {ι : Type*} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ) (r : κ) : Matrix ι ι ℝ :=
  ∑ s, (U : Matrix κ κ ℝ) s r • A s

private lemma mix_symm {ι : Type*} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ)
    (hA : ∀ r, (A r).IsSymm) (r : κ) : (mix U A r).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    fun s => (hA s).apply i j]

private lemma gram_mix {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ) :
    gram (mix U A) = conjugate U (gram A) := by
  ext r t
  simp only [gram, mix, hsInner_sum_left, hsInner_sum_right,
    hsInner_smul_left, hsInner_smul_right, conjugate,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro q hq
  ring

private lemma mix_norm_sum {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ) :
    ∑ r, sqNorm (mix U A r) = ∑ r, sqNorm (A r) := by
  rw [← gram_trace, gram_mix, trace_conjugate, gram_trace]

private lemma comm_sum_left {ι : Type*} [Fintype ι] {τ : Type*} (s : Finset τ) (A : τ → Matrix ι ι ℝ)
    (B : Matrix ι ι ℝ) : comm (∑ t ∈ s, A t) B = ∑ t ∈ s, comm (A t) B := by
  simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

private lemma comm_sum_right {ι : Type*} [Fintype ι] {τ : Type*} (s : Finset τ) (A : Matrix ι ι ℝ)
    (B : τ → Matrix ι ι ℝ) : comm A (∑ t ∈ s, B t) = ∑ t ∈ s, comm A (B t) := by
  simp only [comm, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

private lemma comm_mix_left {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ)
    (B : Matrix ι ι ℝ) (r : κ) :
    comm (mix U A r) B = mix U (fun s => comm (A s) B) r := by
  simp only [mix, comm_sum_left, comm_smul_left]

private lemma comm_mix_right {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : Matrix ι ι ℝ)
    (B : κ → Matrix ι ι ℝ) (r : κ) :
    comm A (mix U B r) = mix U (fun s => comm A (B s)) r := by
  simp only [mix, comm_sum_right, comm_smul_right]

private lemma mix_comm_sum {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℝ) (A : κ → Matrix ι ι ℝ) :
    ∑ r, ∑ s, sqNorm (comm (mix U A r) (mix U A s)) =
      ∑ r, ∑ s, sqNorm (comm (A r) (A s)) := by
  calc
    (∑ r, ∑ s, sqNorm (comm (mix U A r) (mix U A s))) =
        ∑ s, ∑ r, sqNorm (comm (mix U A r) (mix U A s)) := Finset.sum_comm
    _ = ∑ s, ∑ r, sqNorm (comm (A r) (mix U A s)) := by
      apply Finset.sum_congr rfl
      intro s hs
      simp_rw [comm_mix_left]
      exact mix_norm_sum U _
    _ = ∑ r, ∑ s, sqNorm (comm (A r) (mix U A s)) := Finset.sum_comm
    _ = ∑ r, ∑ s, sqNorm (comm (A r) (A s)) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp_rw [comm_mix_right]
      exact mix_norm_sum U _

private lemma family_bound {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (A : κ → Matrix ι ι ℝ) (hA : ∀ r, (A r).IsSymm) :
    ∑ r, ∑ s, sqNorm (comm (A r) (A s)) ≤ (∑ r, sqNorm (A r)) ^ 2 := by
  classical
  obtain ⟨U, d, hd⟩ := diagonalize (gram_symm A)
  have ho (r s : κ) (hrs : r ≠ s) : hsInner (mix U A r) (mix U A s) = 0 := by
    change gram (mix U A) r s = 0
    rw [gram_mix, hd, Matrix.diagonal_apply_ne _ hrs]
  have h := orthogonal_bound (mix U A) (mix_symm U A hA) ho
  rwa [mix_comm_sum, mix_norm_sum] at h

private lemma sum_pairs {τ : Type*} [Fintype τ] [LinearOrder τ] (f : τ → τ → ℝ)
    (hSym : ∀ i j, f i j = f j i) (hDiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) := by
  have hp (i j : τ) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_ge hij.le]
    · subst j; simp [hDiag]
    · simp [hij, not_lt_of_ge hij.le]
  have heq : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hSym j i]
  calc
    (∑ i, ∑ j, f i j) =
        (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [hp]
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) := by
      rw [heq]
      simp only [Finset.sum_filter]
      ring

end SymmetricCommutatorProof

/-- Twice the sum of squared Frobenius norms of the commutators over unordered
pairs of a finite family of real symmetric matrices is bounded by the square
of the sum of their squared Frobenius norms (the DDVV inequality).
The family index order counts each unordered pair once.
Use `open scoped Matrix.Norms.Frobenius` in clients to select the Frobenius norm. -/
public theorem sum_commutator_norm_sq_le_of_isSymm
    {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
    (A : κ → Matrix ι ι ℝ) (hA : ∀ r, (A r).IsSymm) :
    2 * (∑ r, ∑ s ∈ Finset.univ.filter (fun s : κ => r < s),
      ‖A r * A s - A s * A r‖ ^ 2) ≤ (∑ r, ‖A r‖ ^ 2) ^ 2 := by
  have h := SymmetricCommutatorProof.family_bound A hA
  rw [SymmetricCommutatorProof.sum_pairs
    (fun r s => sqNorm (SymmetricCommutatorProof.comm (A r) (A s)))
    (fun r s => SymmetricCommutatorProof.comm_norm_swap _ _)
    (fun r => by rw [SymmetricCommutatorProof.comm_self, SymmetricCommutatorProof.sqNorm_zero])] at h
  simpa only [SymmetricCommutatorProof.comm, sqNorm] using h

end Matrix
