/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Tactic.Module

/-!
# A trace minimum from an ordered symplectic diagonalization

The first `k` coordinate pairs of a supplied Williamson basis minimize the trace of the
compression among all symplectic `2k`-frames. The competing frames need not be orthonormal.
-/

@[expose] public section

open Finset
open scoped MatrixOrder

namespace Matrix
namespace SymplecticTrace

private abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
private abbrev Frame (n k : ℕ) := Matrix (Idx n) (Idx k) ℝ
private abbrev form (n : ℕ) := J (Fin n) ℝ
private abbrev weight {n : ℕ} (d : Fin n → ℝ) := diagonal (Sum.elim d d)
private noncomputable def energy {n k : ℕ} (d : Fin n → ℝ) (X : Frame n k) :=
  (Xᵀ * weight d * X).trace

private lemma rotate {n : ℕ} (d : Fin n → ℝ) :
    (form n)ᵀ * weight d * form n = weight d := by
  rw [show weight d = fromBlocks (diagonal d) 0 0 (diagonal d) from
    (fromBlocks_diagonal d d).symm]
  simp only [form, J, fromBlocks_transpose, fromBlocks_multiply]
  simp

private lemma energy_formula {n k : ℕ} (d : Fin n → ℝ) (X : Frame n k) :
    energy d X = ∑ i, Sum.elim d d i * (X * Xᵀ) i i := by
  rw [energy, trace_mul_cycle]
  simp [trace, Matrix.diag, mul_diagonal, mul_comm, weight]

private lemma energy_nonneg {n k : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (X : Frame n k) :
    0 ≤ energy d X := by
  rw [energy_formula]
  apply sum_nonneg
  intro i _
  apply mul_nonneg (by cases i <;> apply hd)
  exact (posSemidef_self_mul_conjTranspose X).diag_nonneg

private lemma dual_energy {n k : ℕ} (d : Fin n → ℝ) (X : Frame n k) :
    energy d (-(form n * X * form k)) = energy d X := by
  unfold energy
  simp only [transpose_neg, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [show (form k)ᵀ * (Xᵀ * (form n)ᵀ) * weight d * (form n * X * form k) =
    (form k)ᵀ * (Xᵀ * ((form n)ᵀ * weight d * form n) * X) * form k by
      simp only [Matrix.mul_assoc]]
  rw [rotate, trace_mul_cycle, J_transpose, Matrix.mul_neg, J_squared, neg_neg, one_mul]

-- Average X with its symplectic dual Y. The complementary half-difference witnesses both
-- positivity of the excess Gram matrix and the energy lost in taking the average.
private lemma expanding_frame {n k : ℕ} (X : Frame n k) (hx : Xᵀ * form n * X = form k)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∃ W : Frame n k, (Wᵀ * W - 1).PosSemidef ∧ energy d W ≤ energy d X := by
  let Y := -(form n * X * form k)
  have hxy : Xᵀ * Y = 1 := by
    change Xᵀ * -(form n * X * form k) = _
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hx, J_squared, neg_neg]
  have hyx : Yᵀ * X = 1 := by simpa using congrArg transpose hxy
  let W := (1 / 2 : ℝ) • (X + Y)
  let V := (1 / 2 : ℝ) • (X - Y)
  have hgram : Wᵀ * W - 1 = Vᵀ * V := by
    simp only [W, V, transpose_smul, transpose_add, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hxy, hyx]
    module
  have hcost : energy d W + energy d V = energy d X := by
    have h : energy d Y = energy d X := dual_energy d X
    have he : energy d W + energy d V = (1 / 2 : ℝ) * (energy d X + energy d Y) := by
      simp only [energy, W, V, transpose_smul, transpose_add, transpose_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        trace_add, trace_sub, trace_smul, smul_eq_mul]
      ring
    rw [he, h]
    ring
  refine ⟨W, hgram ▸ posSemidef_conjTranspose_mul_self V, ?_⟩
  linarith [energy_nonneg hd V]

-- The polar isometry O of an expanding frame W satisfies O Oᵀ ≤ W Wᵀ.
private lemma polar_frame {n k : ℕ} (W : Frame n k) (hw : (Wᵀ * W - 1).PosSemidef) :
    ∃ O : Frame n k, Oᵀ * O = 1 ∧ (W * Wᵀ - O * Oᵀ).PosSemidef := by
  let B := Wᵀ * W
  have hb : B.PosDef := by
    have h := (PosDef.one : (1 : Frame k k).PosDef).add_posSemidef hw
    simpa [B, add_comm] using h
  let H := CFC.sqrt B
  have hh : Hᵀ = H := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hsq : H * H = B := CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg
  have hu := (CFC.isUnit_sqrt_iff B hb.posSemidef.nonneg).mpr hb.isUnit
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hu
  have hi : H⁻¹ᵀ = H⁻¹ := by rw [transpose_nonsing_inv, hh]
  let O := W * H⁻¹
  have hO : Oᵀ * O = 1 := by
    change (W * H⁻¹)ᵀ * (W * H⁻¹) = 1
    rw [transpose_mul, hi, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W H⁻¹]
    change H⁻¹ * (B * H⁻¹) = 1
    rw [← hsq, Matrix.mul_assoc, H.mul_nonsing_inv hdet, mul_one, H.nonsing_inv_mul hdet]
  refine ⟨O, hO, ?_⟩
  have hrep : O * H = W := by
    change W * H⁻¹ * H = W
    rw [Matrix.mul_assoc, H.nonsing_inv_mul hdet, Matrix.mul_one]
  have hp := hw.mul_mul_conjTranspose_same O
  change (O * (B - 1) * Oᵀ).PosSemidef at hp
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hsq, ← Matrix.mul_assoc O H H, hrep,
    Matrix.mul_assoc, ← hh, ← transpose_mul, hrep] at hp
  exact hp

private lemma prefix_sum {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < k then f i else 0) = ∑ j : Fin k, f (j.castLE hk) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (j : Fin k) _ ↦ j.castLE hk)
  · exact fun j _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩
  · exact fun _ _ _ _ h ↦ Fin.castLE_injective hk h
  · exact fun i hi ↦ ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

-- Each paired row has mass at most two. Moving all mass to the first k pairs minimizes cost.
private lemma least_weighted_mass {n k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ n) (d a : Fin n → ℝ)
    (hd : Monotone d) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2) (hs : ∑ i, a i = 2 * k) :
    2 * ∑ i : Fin k, d (i.castLE hk) ≤ ∑ i, d i * a i := by
  let j : Fin n := ⟨k - 1, by omega⟩
  let c := d j
  have pt (i : Fin n) : (if i.val < k then 2 * (d i - c) else 0) ≤ (d i - c) * a i := by
    split_ifs with hi
    · have h : d i ≤ c := hd (show i ≤ j from (by change i.val ≤ k - 1; omega))
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ha i).2)]
    · have h : c ≤ d i := hd (show j ≤ i from (by change k - 1 ≤ i.val; omega))
      exact mul_nonneg (sub_nonneg.mpr h) (ha i).1
  have he := sum_le_sum (s := univ) fun i _ ↦ pt i
  rw [prefix_sum hk] at he
  simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at he
  linarith only [he]

private lemma orthonormal_bound {n k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ n) (d : Fin n → ℝ)
    (hm : Monotone d) (O : Frame n k) (ho : Oᵀ * O = 1) :
    2 * ∑ j : Fin k, d (j.castLE hk) ≤ energy d O := by
  let P := O * Oᵀ
  have ht : Pᵀ = P := by simp [P]
  have hp : P * P = P := by
    change (O * Oᵀ) * (O * Oᵀ) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O, ho, Matrix.one_mul]
  have hb (i : Idx n) : 0 ≤ P i i ∧ P i i ≤ 1 := by
    have h₁ := (posSemidef_self_mul_conjTranspose O).diag_nonneg (i := i)
    have h₂ := (posSemidef_self_mul_conjTranspose (1 - P)).diag_nonneg (i := i)
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, ht,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp, sub_self, sub_zero] at h₂
    exact ⟨h₁, sub_nonneg.mp (by simpa [sub_apply] using h₂)⟩
  let a (i : Fin n) := P (.inl i) (.inl i) + P (.inr i) (.inr i)
  have hs : ∑ i, a i = 2 * k := by
    have h : P.trace = (k : ℝ) + k := by
      rw [show P.trace = _ from trace_mul_comm O Oᵀ, ho, trace_one]
      simp [Idx]
    simpa only [trace, Matrix.diag_apply, Fintype.sum_sum_type, a, sum_add_distrib, two_mul] using h
  have hb' (i : Fin n) : 0 ≤ a i ∧ a i ≤ 2 := by
    refine ⟨add_nonneg (hb _).1 (hb _).1, ?_⟩
    dsimp [a]
    linarith [(hb (.inl i)).2, (hb (.inr i)).2]
  have he := least_weighted_mass hk₀ hk d a hm hb' hs
  rw [energy_formula, Fintype.sum_sum_type]
  simpa only [a, mul_add, sum_add_distrib, P, Sum.elim_inl, Sum.elim_inr] using he

private lemma frame_bound {n k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ n) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hm : Monotone d) (X : Frame n k) (hx : Xᵀ * form n * X = form k) :
    2 * ∑ j : Fin k, d (j.castLE hk) ≤ energy d X := by
  obtain ⟨W, hw, hs⟩ := expanding_frame X hx d fun i ↦ (hd i).le
  obtain ⟨O, ho, hp⟩ := polar_frame W hw
  refine ((orthonormal_bound hk₀ hk d hm O ho).trans ?_).trans hs
  rw [energy_formula, energy_formula]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (sub_nonneg.mp (hp.diag_nonneg (i := i)))
  cases i <;> exact (hd _).le

private abbrev pick {n k : ℕ} (hk : k ≤ n) : Idx k → Idx n :=
  Sum.map (Fin.castLE hk) (Fin.castLE hk)

private lemma compress {n k : ℕ} (hk : k ≤ n) (S A : Frame n n) :
    (S.submatrix id (pick hk))ᵀ * A * S.submatrix id (pick hk) =
      (Sᵀ * A * S).submatrix (pick hk) (pick hk) := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

private lemma pick_form {n k : ℕ} (hk : k ≤ n) :
    (form n).submatrix (pick hk) (pick hk) = form k := by
  ext i j
  cases i <;> cases j <;> simp [pick, form, J, submatrix_apply, Matrix.one_apply, Fin.castLE_inj]

private lemma pick_weight {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) :
    ((weight d).submatrix (pick hk) (pick hk)).trace = 2 * ∑ i : Fin k, d (i.castLE hk) := by
  simp [trace, Matrix.diag, submatrix_apply, weight, pick, Fintype.sum_sum_type, two_mul, Idx]

end SymplecticTrace

open SymplecticTrace in
/-- **Symplectic trace minimum from a supplied ordered Williamson diagonalization.**
Let $A$ be real positive definite of size $2n$, and suppose a symplectic matrix $S$ is given
with $S^{\mathsf T}AS=\operatorname{diag}(D,D)$, where the diagonal entries $d_j$ of $D$
are nondecreasing. For $1\le k\le n$, the minimum of $\operatorname{tr}(M^{\mathsf T}AM)$ over
all $2n$-by-$2k$ matrices with $M^{\mathsf T}J_{2n}M=J_{2k}$ is $2\sum_{j=1}^k d_j$.
The first $k$ columns in each half of $S$ together form a minimizing frame.

Source: stated in R. Bhatia and T. Jain, *On symplectic eigenvalues of positive definite
matrices*, Journal of Mathematical Physics 56 (2015), 112201 (https://doi.org/10.1063/1.4935852),
read in arXiv:1803.04647v1, Theorem 5(i), (21), pp. 5–6
(https://arxiv.org/pdf/1803.04647v1#page=5), attributing the trace minimum to Hiroshima.
The equality case after (45), p. 16, gives a minimizing frame of symplectic eigenvectors. Here
the ordered diagonalization is a hypothesis and supplies those columns. -/
theorem PosDef.isLeast_trace_of_symplectic_diagonalization {n k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ n)
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (S : symplecticGroup (Fin n) ℝ) (d : Fin n → ℝ) (hm : Monotone d)
    (hD : S.valᵀ * A * S.val = diagonal (Sum.elim d d)) :
    let M₀ := S.val.submatrix id (Sum.map (Fin.castLE hk) (Fin.castLE hk))
    (M₀ᵀ * J (Fin n) ℝ * M₀ = J (Fin k) ℝ ∧
      (M₀ᵀ * A * M₀).trace = 2 * ∑ i : Fin k, d (i.castLE hk)) ∧
    IsLeast {r : ℝ | ∃ M : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ,
      Mᵀ * J (Fin n) ℝ * M = J (Fin k) ℝ ∧ (Mᵀ * A * M).trace = r}
      (2 * ∑ i : Fin k, d (i.castLE hk)) := by
  intro M₀
  have hS := SymplecticGroup.mem_iff'.mp S.2
  have hM : M₀ᵀ * form n * M₀ = form k := by rw [compress hk S.val (form n), hS, pick_form]
  have hval : (M₀ᵀ * A * M₀).trace = 2 * ∑ i : Fin k, d (i.castLE hk) := by
    rw [compress hk S.val A, hD, pick_weight hk d]
  have hu : IsUnit S.val := S.val.isUnit_iff_isUnit_det.mpr (SymplecticGroup.symplectic_det S.2)
  have hd (i : Fin n) : 0 < d i := by
    have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hA
    change (S.valᵀ * A * S.val).PosDef at h
    rw [hD] at h
    exact (posDef_diagonal_iff.mp h) (Sum.inl i)
  refine ⟨⟨hM, hval⟩, ⟨M₀, hM, hval⟩, ?_⟩
  rintro _ ⟨M, hj, rfl⟩
  let X := (S⁻¹).val * M
  have rep : S.val * X = M := by
    rw [show S.val * X = (S.val * (S⁻¹).val) * M from (Matrix.mul_assoc ..).symm]
    have h := congrArg Subtype.val (mul_inv_cancel S)
    change S.val * (S⁻¹).val = 1 at h
    rw [h, Matrix.one_mul]
  have ident (B : Frame n n) : Mᵀ * B * M = Xᵀ * (S.valᵀ * B * S.val) * X := by
    conv_lhs => rw [← rep, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [ident, hS] at hj
  rw [ident, hD]
  exact frame_bound hk₀ hk d hd hm X hj

end Matrix
