/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith

/-!
# The rotation trace maximum from a real singular value decomposition

Maximizing over the special orthogonal group rather than the full orthogonal group can
cost twice the least singular value. The last singular direction absorbs the orientation change.
-/

@[expose] public section

open Finset

namespace Matrix
namespace KabschUmeyama

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_cases {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) :
    Q.det = 1 ∨ Q.det = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff _ _).mp hQ)
  simp only [det_mul, det_transpose, det_one] at h
  exact sq_eq_one_iff.mp (by simpa [pow_two] using h)

private lemma diag_le {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) (i : ι) :
    Q i i ≤ 1 := by
  have h := congrArg (fun A : Matrix ι ι ℝ ↦ A i i) ((mem_orthogonalGroup_iff _ _).mp hQ)
  simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at h
  have hi := single_le_sum (f := fun j ↦ Q i j * Q i j) (fun j _ ↦ mul_self_nonneg _) (mem_univ i)
  nlinarith only [hi, h]

-- A reversing orthogonal map has a -1 direction, so the squared Frobenius norm of 1-Q is
-- at least four. Its row norms give exactly twice the trace deficit.
private lemma trace_deficit {Q : Matrix ι ι ℝ} (hQ : Q ∈ orthogonalGroup ι ℝ) (hd : Q.det = -1) :
    2 ≤ ∑ i, (1 - Q i i) := by
  have ho := (mem_orthogonalGroup_iff _ _).mp hQ
  have hm : Q * (1 + Qᵀ) = Q + 1 := by rw [Matrix.mul_add, Matrix.mul_one, ho]
  have hzero : (1 + Q).det = 0 := by
    have h := congrArg det hm
    rw [det_mul, hd, show 1 + Qᵀ = (1 + Q)ᵀ by simp, det_transpose, add_comm Q 1] at h
    linarith
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.mpr hzero
  have hpos : 0 < ∑ i, v i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg (fun i _ ↦ sq_nonneg _)) ?_
    intro hz
    apply hv
    ext i
    exact (sum_sq_eq_zero_iff univ v).mp hz.symm i (mem_univ i)
  let B := 1 - Q
  have happly (i : ι) : ∑ j, B i j * v j = 2 * v i := by
    have hi := congrFun hker i
    rw [add_mulVec, one_mulVec] at hi
    change v i + (Q *ᵥ v) i = 0 at hi
    change (B *ᵥ v) i = _
    dsimp only [B]
    rw [sub_mulVec, one_mulVec]
    change v i - (Q *ᵥ v) i = _
    linarith
  have hc := sum_le_sum (s := univ) fun i _ ↦ sum_mul_sq_le_sq_mul_sq univ (B i) v
  simp_rw [happly, mul_pow] at hc
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hc
  have hl : (4 : ℝ) ≤ ∑ i, ∑ j, B i j ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hc) hpos
  have hB : B * Bᵀ = (1 - Q) - Qᵀ + 1 := by
    simp only [B, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, ho]
    abel
  have he (i : ι) : ∑ j, B i j ^ 2 = 2 * (1 - Q i i) := by
    have hi := congrArg (fun A : Matrix ι ι ℝ ↦ A i i) hB
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply, one_apply_eq]
      at hi
    simp only [pow_two]
    linarith
  simp_rw [he] at hl
  rw [← Finset.mul_sum] at hl
  linarith

private abbrev Sq (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

private lemma weighted {n : ℕ} {Q : Sq n} (hQ : Q ∈ orthogonalGroup _ ℝ) (s : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 ≤ s i) (hm : Antitone s) :
    (Q * diagonal s).trace ≤ (∑ i, s i) - (1 - Q.det) * s (Fin.last n) := by
  have tr : (Q * diagonal s).trace = ∑ i, Q i i * s i := by simp [trace, Matrix.diag, mul_diagonal]
  rw [tr]
  rcases det_cases hQ with h | h
  · rw [h]
    simp only [sub_self, zero_mul, sub_zero]
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_left (hp i) (diag_le hQ i)
  · have hs := trace_deficit hQ h
    have pt (i : Fin (n + 1)) :=
      mul_le_mul_of_nonneg_left (hm (Fin.le_last i)) (sub_nonneg.mpr (diag_le hQ i))
    have ht := sum_le_sum (s := univ) fun i _ ↦ pt i
    rw [← Finset.sum_mul] at ht
    have hstar := (mul_le_mul_of_nonneg_right hs (hp (Fin.last n))).trans ht
    simp only [sub_mul, one_mul, sum_sub_distrib] at hstar
    rw [h]
    linarith only [hstar]

private def flip {n : ℕ} (δ : ℝ) : Sq n := diagonal fun i ↦ if i = Fin.last n then δ else 1

private lemma flip_orth {n : ℕ} {δ : ℝ} (h : δ ^ 2 = 1) :
    flip (n := n) δ ∈ orthogonalGroup _ ℝ := by
  rw [mem_orthogonalGroup_iff, flip, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases hi : i = Fin.last n <;> simp [hi, ← pow_two, h]

private lemma flip_det {n : ℕ} (δ : ℝ) : (flip (n := n) δ).det = δ := by simp [flip, det_diagonal]

private lemma flip_trace {n : ℕ} (δ : ℝ) (s : Fin (n + 1) → ℝ) :
    (flip δ * diagonal s).trace = (∑ i, s i) - (1 - δ) * s (Fin.last n) := by
  rw [flip, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc s]
  simp [Fin.castSucc_ne_last]
  ring

end KabschUmeyama

open KabschUmeyama in
/-- **Kabsch–Umeyama rotation maximizing a real matrix trace.**
Suppose a real square matrix of size $d\ge1$ has a supplied singular value decomposition
$M=V\operatorname{diag}(\sigma)W^{\mathsf T}$ with nonincreasing singular values. Set
$\delta=\det(VW)$. The matrix $U=W\operatorname{diag}(1,\ldots,1,\delta)V^{\mathsf T}$ is a
rotation and attains the maximum of $\operatorname{tr}(RM)$ over $R\in SO(d)$. Its value is
$\sum_i\sigma_i-(1-\delta)\sigma_d$. Zero and repeated singular values are allowed.

Source: J. Lawrence, J. Bernal and C. Witzgall, *A purely algebraic justification of the
Kabsch–Umeyama algorithm*, Journal of Research of the National Institute of Standards and
Technology 124 (2019), 124028 (https://doi.org/10.6028/jres.124.028), read in arXiv:1902.03138v1,
§2, Proposition 1 and the theorem and proof on pp. 4–6 (https://arxiv.org/pdf/1902.03138v1#page=5).
The authors give the two determinant cases for the rotation and its value, attributing the
algorithm to Kabsch and Umeyama. -/
theorem kabsch_umeyama_trace_maximum {n : ℕ} (M V W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (s : Fin (n + 1) → ℝ) (hV : V ∈ orthogonalGroup _ ℝ) (hW : W ∈ orthogonalGroup _ ℝ)
    (hp : ∀ i, 0 ≤ s i) (hs : Antitone s) (hM : M = V * diagonal s * Wᵀ) :
    let δ := (V * W).det
    let U := W * diagonal (fun i ↦ if i = Fin.last n then δ else 1) * Vᵀ
    let v := (∑ i, s i) - (1 - δ) * s (Fin.last n)
    (U ∈ specialOrthogonalGroup _ ℝ ∧ (U * M).trace = v) ∧
    IsGreatest {r : ℝ | ∃ R ∈ specialOrthogonalGroup (Fin (n + 1)) ℝ, (R * M).trace = r} v := by
  intro δ U v
  have hd : δ ^ 2 = 1 := by
    rcases det_cases (mul_mem hV hW) with h | h <;> change (V * W).det ^ 2 = 1 <;> rw [h] <;>
      norm_num
  have hv := (mem_orthogonalGroup_iff' _ _).mp hV
  have hw := (mem_orthogonalGroup_iff' _ _).mp hW
  have hvt : Vᵀ ∈ orthogonalGroup _ ℝ := (mem_orthogonalGroup_iff _ _).mpr (by simpa using hv)
  have hwt : Wᵀ ∈ orthogonalGroup _ ℝ := (mem_orthogonalGroup_iff _ _).mpr (by simpa using hw)
  have hU : U ∈ specialOrthogonalGroup _ ℝ := by
    apply mem_specialOrthogonalGroup_iff.mpr
    refine ⟨mul_mem (mul_mem hW (flip_orth hd)) hvt, ?_⟩
    change (W * flip δ * Vᵀ).det = 1
    rw [det_mul, det_mul, det_transpose, flip_det]
    convert hd using 1
    dsimp [δ]
    rw [det_mul]
    ring
  have cycle (R : Sq n) : (R * M).trace = (Wᵀ * R * V * diagonal s).trace := by
    rw [hM, ← Matrix.mul_assoc R, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have coord : Wᵀ * U * V = flip δ := by
    change Wᵀ * (W * flip δ * Vᵀ) * V = flip δ
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ W, hw, Matrix.one_mul, hv, Matrix.mul_one]
  have hval : (U * M).trace = v := by rw [cycle, coord, flip_trace]
  refine ⟨⟨hU, hval⟩, ⟨U, hU, hval⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨ho, hr⟩ := mem_specialOrthogonalGroup_iff.mp hR
  have hdR : (Wᵀ * R * V).det = δ := by dsimp [δ]; simp [det_mul, hr, mul_comm]
  have h := weighted (mul_mem (mul_mem hwt ho) hV) s hp hs
  rw [hdR] at h
  rw [cycle]
  exact h

end Matrix
