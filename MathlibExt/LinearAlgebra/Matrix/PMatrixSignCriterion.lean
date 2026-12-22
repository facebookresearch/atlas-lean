/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Positive principal minors and coordinate sign non-reversal

Mix each row of a matrix independently with the corresponding row of the identity. Row
multilinearity expresses the determinant as a sum of principal minors with nonnegative
weights. A nonzero vector with no strictly positive coordinate product is a null vector of
one such mixture. Conversely, if every mixture is nonsingular, following a path from the
identity to a row selection shows that its principal minor is positive, not just nonzero.
-/

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private noncomputable def mix (A : Matrix ι ι ℝ) (t : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ t i * A i j + (1 - t i) * (1 : Matrix ι ι ℝ) i j

/- Multilinearity expands the determinant into a weighted sum of principal minors. -/
private theorem mix_det_eq_sum (A : Matrix ι ι ℝ) (t : ι → ℝ) :
    (mix A t).det = ∑ s : Finset ι, (∏ i, if i ∈ s then t i else 1 - t i) *
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let u := fun i ↦ t i • A.row i
  let v := fun i ↦ (1 - t i) • (1 : Matrix ι ι ℝ).row i
  change detRowAlternating (u + v) = _
  rw [detRowAlternating.map_add_univ]
  refine sum_congr rfl fun s _ ↦ ?_
  have hrows : s.piecewise u v = fun i ↦ (if i ∈ s then t i else 1 - t i) •
      s.piecewise A.row (1 : Matrix ι ι ℝ).row i := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, u, v]
  rw [hrows, detRowAlternating.map_smul_univ, smul_eq_mul]
  rw [← det_piecewise_one_eq_submatrix_det A s]
  rfl

/- If all principal minors are positive, independently mixing each row with its identity
row with a coefficient in the unit interval leaves the determinant positive. -/
private theorem mix_det_pos (A : Matrix ι ι ℝ)
    (hA : ∀ s : Finset ι, 0 < (A.submatrix (Subtype.val : s → ι) Subtype.val).det)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : 0 < (mix A t).det := by
  classical
  rw [mix_det_eq_sum]
  apply sum_pos'
  · intro s _
    refine mul_nonneg (prod_nonneg fun i _ ↦ ?_) (hA s).le
    split
    · exact (ht i).1
    · exact sub_nonneg.mpr (ht i).2
  · refine ⟨univ.filter (fun i ↦ t i = 1), mem_univ _, mul_pos (prod_pos fun i _ ↦ ?_) (hA _)⟩
    by_cases hi : t i = 1
    · simp [hi]
    · simpa [hi] using sub_pos.mpr (lt_of_le_of_ne (ht i).2 hi)

private lemma exists_zero_mix {a b : ℝ} (hab : a * b ≤ 0) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (1 - t) * a + t * b = 0 := by
  by_cases ha : a = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ha]⟩
  have hd : a - b ≠ 0 := by
    intro h
    have he : a = b := sub_eq_zero.mp h
    subst b
    exact (mul_self_pos.mpr ha).not_ge hab
  refine ⟨a / (a - b), ?_, ?_⟩
  · rcases mul_nonpos_iff.mp hab with ⟨ha', hb⟩ | ⟨ha', hb⟩
    · have h : 0 < a - b := lt_of_le_of_ne (sub_nonneg.mpr (hb.trans ha')) (Ne.symm hd)
      exact ⟨div_nonneg ha' h.le, (div_le_one h).mpr (by linarith)⟩
    · have h : a - b < 0 := lt_of_le_of_ne (sub_nonpos.mpr (ha'.trans hb)) hd
      exact ⟨div_nonneg_of_nonpos ha' h.le, (div_le_one_of_neg h).mpr (by linarith)⟩
  · linear_combination -(div_mul_cancel₀ a hd)

private lemma mix_ne_zero_of_mul_pos {a b t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hab : 0 < a * b) :
    (1 - t) * a + t * b ≠ 0 := by
  rcases ht.1.eq_or_lt with rfl | ht'
  · simpa using (left_ne_zero_of_mul (ne_of_gt hab))
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg hs ha.le) (mul_pos ht' hb)).ne'
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs ha.le)
      (mul_neg_of_pos_of_neg ht' hb)).ne

private lemma mix_mulVec_apply (A : Matrix ι ι ℝ) (t x : ι → ℝ) (i : ι) :
    (mix A t *ᵥ x) i = (1 - t i) * x i + t i * (A *ᵥ x) i := by
  change (∑ j, (t i * A i j + (1 - t i) * (1 : Matrix ι ι ℝ) i j) * x j) = _
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  change t i * (A *ᵥ x) i + (1 - t i) * ((1 : Matrix ι ι ℝ) *ᵥ x) i = _
  rw [Matrix.one_mulVec, add_comm]

/- Every nonzero vector has a coordinate of the same strict sign as its image if and only if
all rowwise convex mixtures of the identity and the matrix are nonsingular. -/
private theorem sign_iff_nonsing (A : Matrix ι ι ℝ) :
    (∀ x : ι → ℝ, x ≠ 0 → ∃ i, 0 < x i * (A *ᵥ x) i) ↔
      ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) → (mix A t).det ≠ 0 := by
  constructor
  · intro hsign t ht hdet
    obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i, hi⟩ := hsign x hx
    apply mix_ne_zero_of_mul_pos (ht i) hi
    simpa only [mix_mulVec_apply, Pi.zero_apply] using congrFun hker i
  · intro hnonsing x hx
    by_contra! h
    choose t ht heq using fun i ↦ exists_zero_mix (h i)
    apply hnonsing t ht
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, funext fun i ↦
      (mix_mulVec_apply A t x i).trans (heq i)⟩

private lemma principal_pos_of_mix_ne
    (A : Matrix ι ι ℝ) (h : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) → (mix A t).det ≠ 0)
    (s : Finset ι) : 0 < (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let t (r : ℝ) (i : ι) : ℝ := if i ∈ s then r else 0
  let f (r : ℝ) := (mix A (t r)).det
  have hcont : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hi : i ∈ s
    · simpa only [mix, t, Matrix.of_apply, ite_eq_left hi] using
        (show Continuous (fun r : ℝ ↦ r * A i j + (1 - r) * (1 : Matrix ι ι ℝ) i j) by fun_prop)
    · simpa only [mix, t, Matrix.of_apply, ite_eq_right hi] using
        (continuous_const (y := (0 : ℝ) * A i j + (1 - 0) * (1 : Matrix ι ι ℝ) i j) :
          Continuous (fun _ : ℝ ↦ _))
  have h₀ : f 0 = 1 := by
    have hI : mix A (t 0) = 1 := by ext i j; simp [mix, t]
    simp [f, hI]
  have h₁ : f 1 = (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
    have hrows : mix A (t 1) = of (s.piecewise A.row (1 : Matrix ι ι ℝ).row) := by
      ext i j
      by_cases hi : i ∈ s <;> simp [mix, t, Finset.piecewise, hi, Matrix.row]
    exact (congrArg Matrix.det hrows).trans (det_piecewise_one_eq_submatrix_det A s)
  rw [← h₁]
  by_contra! hn
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hn, h₀ ▸ zero_le_one⟩)
  apply h (t r) _ hz
  intro i
  by_cases hi : i ∈ s <;> simp [t, hi, hr.1, hr.2]

/-- **P-matrix sign non-reversal criterion.**

Let $A$ be a real square matrix. All principal minors of $A$ are strictly positive if and only
if, for every nonzero real vector $x$, there is a coordinate $i$ such that $x_i(Ax)_i>0$.
A principal minor uses the same subset of indices for rows and columns; the empty minor is one.
The matrix need not be symmetric. The condition asks for a single positive coordinate product,
not positivity of the sum $x^{\mathsf T}Ax$.

Source: P. N. Choudhury, M. R. Kannan and A. Khare, *Sign non-reversal property for totally
non-negative and totally positive matrices, and testing total positivity of their interval hull*,
Bulletin of the London Mathematical Society 53 (2021), no. 4, 981–990
([DOI](https://doi.org/10.1112/blms.12475)), read in
[arXiv:2007.09999v4, Theorem 2.1, p. 5](https://arxiv.org/pdf/2007.09999v4#page=5).
They state the criterion there, crediting Gale and Nikaido [12] (not consulted). The proof
using row mixtures and determinant continuity is given here. The source takes $n\ge1$; the empty
matrix also satisfies the equivalence, since its sole principal minor is one and there is no
nonzero vector. -/
public theorem principalMinors_pos_iff_sign_nonreversal (A : Matrix ι ι ℝ) :
    (∀ s : Finset ι, 0 < (A.submatrix (Subtype.val : s → ι) Subtype.val).det) ↔
      ∀ x : ι → ℝ, x ≠ 0 → ∃ i, 0 < x i * (A *ᵥ x) i := by
  rw [sign_iff_nonsing]
  exact ⟨fun hA t ht ↦ (mix_det_pos A hA t ht).ne', principal_pos_of_mix_ne A⟩

end Matrix
