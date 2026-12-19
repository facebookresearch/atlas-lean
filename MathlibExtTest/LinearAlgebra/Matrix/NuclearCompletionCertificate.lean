/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NuclearCompletionCertificate
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic

/-! # Concrete tests of the nuclear-norm completion certificate

Both positive tests omit the bottom-right entry. We also compute the objective independently
from singular values and exhibit failures of recovery rather than merely failures of hypotheses.
-/

open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

noncomputable section

namespace Matrix.CompletionCertificate

private abbrev M (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

-- The zero-normal condition is precisely the usual tangent-space parametrization.
example {m n r : ℕ} (U : M m r) (V : M n r) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (H : M m n) : normalPart U V H = 0 ↔ ∃ (Z : M n r) (K : M m r), H = U * Zᵀ + K * Vᵀ := by
  have hcomp : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, show Uᵀ * U = 1 from hU,
      Matrix.mul_one, sub_self]
  have hcomp' : Vᵀ * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, show Vᵀ * V = 1 from hV,
      Matrix.one_mul, sub_self]
  constructor
  · intro hz
    refine ⟨Hᵀ * U, (1 - U * Uᵀ) * H * V, ?_⟩
    rw [normalPart, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc _ V, ← hz, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  · rintro ⟨Z, K, rfl⟩
    rw [normalPart, Matrix.mul_add, ← Matrix.mul_assoc _ U, hcomp, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc (1 - U * Uᵀ) K, Matrix.mul_assoc _ Vᵀ, hcomp', Matrix.mul_zero]

private def mask : Finset (Fin 2 × Fin 2) := Finset.univ.erase (1, 1)

private lemma mem_mask (i j : Fin 2) : (i, j) ∈ mask ↔ (i, j) ≠ (1, 1) := by simp [mask]

private lemma unobserved_eq (H : M 2 2) (h : ∀ i j, (i, j) ∈ mask → H i j = 0) :
    H = !![0, 0; 0, H 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _ (by decide)

private def axis : M 2 1 := fun i _ => if i = 0 then 1 else 0
private def axisDual : M 2 2 := !![1, 0; 0, 0]
private def completion (t : ℝ) : M 2 2 := !![2, 0; 0, t]

private theorem axis_iso : axisᵀ * axis = 1 := by
  ext i j; fin_cases i; fin_cases j
  norm_num [axis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem axis_base :
    axis * diagonal (fun _ : Fin 1 => (2 : ℝ)) * axisᵀ = completion 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis, completion, Matrix.mul_apply]

private theorem axis_sign : axis * axisᵀ = axisDual := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis, axisDual, Matrix.mul_apply]

private theorem axis_normal (H : M 2 2) : normalPart axis axis H = !![0, 0; 0, H 1 1] := by
  rw [normalPart, axis_sign]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [axisDual, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem axis_tangent_iff (H : M 2 2) : normalPart axis axis H = 0 ↔ H 1 1 = 0 := by
  rw [axis_normal]
  constructor
  · intro h; exact congrFun (congrFun h 1) 1
  · intro h; ext i j; fin_cases i <;> fin_cases j <;> simp [h]

private theorem axis_injective (H : M 2 2) (ht : normalPart axis axis H = 0)
    (h : ∀ i j, (i, j) ∈ mask → H i j = 0) : H = 0 := by
  rw [unobserved_eq H h, (axis_tangent_iff H).mp ht]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem completion_iff (X : M 2 2) :
    (∀ i j, (i, j) ∈ mask → X i j = completion 0 i j) ↔ X = completion (X 1 1) := by
  constructor
  · intro h; ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h _ _ (by decide)
  · intro h i j hij
    conv_lhs => rw [h]
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((mem_mask _ _).mp hij rfl).elim

open Matrix.EckartYoungFrobenius in
/-- The square of the sum of the two singular values is the sum of their squares plus twice
 their product. This oracle does not use either of the theorems under test. -/
private theorem nuclearNorm_sq_two (A : M 2 2) : nuclearNorm A ^ 2 =
    A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 + 2 * |A.det| := by
  let L := Matrix.toEuclideanLin A
  have hS : L.singularValues.support ⊆ Finset.range 2 := by
    intro i hi
    rw [Finset.mem_range]
    by_contra! hn
    exact Finsupp.mem_support_iff.mp hi (L.singularValues_of_finrank_le (by simpa using hn))
  have hsum (f : ℝ → ℝ) (hf : f 0 = 0) : L.singularValues.sum (fun _ s => f s) =
      f (L.singularValues 0) + f (L.singularValues 1) := by
    unfold Finsupp.sum
    rw [Finset.sum_subset hS (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi]; exact hf)]
    simp [Finset.sum_range_succ]
  have hn : nuclearNorm A = L.singularValues 0 + L.singularValues 1 := hsum id rfl
  have hs := (frobSq_eq_sum_sq_singularSeq A).trans (hsum (· ^ 2) (by norm_num))
  simp only [frobSq, Fin.sum_univ_two] at hs
  have hp := L.normDet_eq_prod_singularValues
  rw [L.normDet_eq_abs_det] at hp
  have hd : L.det = A.det := by simp [L, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [hd, Finset.prod_range_succ] at hp
  rw [hn]; nlinarith

private theorem nuclearNorm_completion (t : ℝ) : nuclearNorm (completion t) = 2 + |t| := by
  apply (sq_eq_sq₀ (nuclearNorm_nonneg _) (by positivity : 0 ≤ 2 + |t|)).mp
  rw [nuclearNorm_sq_two]
  simp [completion, det_fin_two, abs_mul]
  ring_nf
  simp
  ring

-- Apply the public theorem, not the oracle, to get strictness for all distinct completions.
example (t : ℝ) (ht : t ≠ 0) : 2 < nuclearNorm (completion t) := by
  have hN : normalPart axis axis axisDual = 0 := (axis_tangent_iff _).2 rfl
  have h := nuclearNorm_lt_of_completion_certificate mask axis axis (fun _ => 2)
    axis_iso axis_iso (by norm_num) (completion 0) axis_base.symm axis_injective axisDual
    (by
      intro i j hij
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Classical.not_not.mp (mt (mem_mask i j).mpr hij))
      rfl)
    (by rw [hN, sub_zero, axis_sign]) (by simp [hN]) (completion t)
    ((completion_iff _).2 rfl) (fun h => ht (congrFun (congrFun h 1) 1))
  simpa [nuclearNorm_completion 0] using h

-- At the base matrix, a signed normal perturbation supplies a nonzero supporting functional.
private lemma op_outer (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    ‖(toEuclideanLin (c • vecMulVec (fun i => v i) (fun i => v i))).toContinuousLinearMap‖ =
      |c| * (‖v‖ * ‖v‖) := by
  have hv := InnerProductSpace.symm_toEuclideanLin_rankOne v v
  simp only [star_trivial] at hv
  rw [← hv, map_smul, LinearEquiv.apply_symm_apply]
  change ‖c • InnerProductSpace.rankOne ℝ v v‖ = _
  rw [norm_smul, Real.norm_eq_abs, InnerProductSpace.norm_rankOne]

example (c t : ℝ) (hc : |c| ≤ 1) : 2 + c * t ≤ nuclearNorm (completion t) := by
  let W (x : ℝ) : M 2 2 := !![0, 0; 0, x]
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hop : ‖(toEuclideanLin (W c)).toContinuousLinearMap‖ ≤ 1 := by
    have he : W c = c • vecMulVec (fun i => e i) (fun i => e i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, e]
    have he' : ‖e‖ ^ 2 = 1 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, e]
    rw [he, op_outer, ← sq, he', mul_one]
    exact hc
  have h := nuclearNorm_supporting_bound axis axis (fun _ => 2) axis_iso axis_iso (by norm_num)
    (W c) (W t) (axis_normal _) hop
  dsimp only at h
  have hadd : completion 0 + W t = completion t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [completion, W]
  simpa [axis_base, axis_sign, hadd, nuclearNorm_completion 0, axisDual, W, trace,
    Matrix.mul_apply, Fin.sum_univ_two] using h

-- A non-axis example with nonzero slack: the forced normal correction has norm 9/16.
private def tilted : M 2 1 := fun i _ => ![4/5, 3/5] i
private def tiltedDual : M 2 2 := !![7/16, 3/4; 3/4, 0]

private theorem tilted_iso : tiltedᵀ * tilted = 1 := by
  ext i j; fin_cases i; fin_cases j
  norm_num [tilted, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem tilted_normal_norm :
    ‖(toEuclideanLin (normalPart tilted tilted tiltedDual)).toContinuousLinearMap‖ = 9/16 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ)/5, -(4/5)]
  have he : normalPart tilted tilted tiltedDual = (-(9/16) : ℝ) •
      vecMulVec (fun i => v i) (fun i => v i) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [tilted, tiltedDual, normalPart, Matrix.mul_apply, Fin.sum_univ_two, one_apply,
        vecMulVec_apply, v]
  have hv : ‖v‖ ^ 2 = 1 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, v]
  rw [he, op_outer, ← sq, hv]; norm_num

example (t : ℝ) (ht : t ≠ 9) : nuclearNorm (!![16, 12; 12, 9] : M 2 2) <
    nuclearNorm (!![16, 12; 12, t] : M 2 2) := by
  apply nuclearNorm_lt_of_completion_certificate mask tilted tilted (fun _ => 25)
    tilted_iso tilted_iso (by norm_num) _ _ _ tiltedDual _ _ _ _ _ _
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [tilted, Matrix.mul_apply]
  · intro H hT hΩ
    have he := unobserved_eq H hΩ
    have h := congrFun (congrFun hT 1) 1
    rw [he] at h
    norm_num [normalPart, tilted, Matrix.mul_apply, Fin.sum_univ_two, one_apply] at h
    have hz : H 1 1 = 0 := by linarith
    rw [he, hz]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Classical.not_not.mp (mt (mem_mask i j).mpr hij))
    rfl
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [tilted, tiltedDual, normalPart, Matrix.mul_apply, Fin.sum_univ_two, one_apply]
  · rw [tilted_normal_norm]; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((mem_mask _ _).mp hij rfl).elim
  · exact fun h => ht (congrFun (congrFun h 1) 1)

-- Removing injectivity alone allows ties. At the identity the tangent space is everything;
-- the identity is a supported strict certificate on the diagonal but cannot see off-diagonals.
private def eye : M 2 2 := 1

example : eyeᵀ * eye = 1 ∧ eye * diagonal (fun _ => (1 : ℝ)) * eyeᵀ = eye ∧
    (∀ i j, i ≠ j → eye i j = 0) ∧ eye - normalPart eye eye eye = eye * eyeᵀ ∧
    ‖(toEuclideanLin (normalPart eye eye eye)).toContinuousLinearMap‖ < 1 ∧
    ∃ H : M 2 2, normalPart eye eye H = 0 ∧ (∀ i, H i i = 0) ∧ H ≠ 0 := by
  refine ⟨by simp [eye], by simp [eye, ← diagonal_one], fun i j h => by simp [eye, h],
    by simp [eye, normalPart], by simp [eye, normalPart], !![0, 1; 1, 0],
    by simp [eye, normalPart], ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro h; have := congrFun (congrFun h 0) 1; norm_num at this

private lemma diagonal_only_ties (a : ℝ) (ha : |a| ≤ 1) :
    nuclearNorm (!![1, a; a, 1] : M 2 2) = 2 := by
  apply (sq_eq_sq₀ (nuclearNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [nuclearNorm_sq_two]
  simp [det_fin_two]
  have hsq := sq_le_sq₀ (abs_nonneg a) zero_le_one |>.2 ha
  rw [sq_abs] at hsq
  rw [abs_of_nonneg (by nlinarith : 0 ≤ 1 - a * a)]
  ring

example : ¬ ∀ X : M 2 2, (∀ i, X i i = eye i i) → X ≠ eye → nuclearNorm eye < nuclearNorm X := by
  intro h
  have he : eye = (!![1, 0; 0, 1] : M 2 2) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hlt := h !![1, 1; 1, 1] (by intro i; fin_cases i <;> rfl) (by
    intro heq; have := congrFun (congrFun heq 0) 1; norm_num [eye] at this)
  rw [he, diagonal_only_ties 0 (by norm_num), diagonal_only_ties 1 (by norm_num)] at hlt
  exact (lt_irrefl _ hlt)

-- The same three observations as the positive examples need not recover a rank-one matrix.
example : let A : M 2 2 := !![1, 2; 2, 4]; let B : M 2 2 := !![1, 2; 2, 1];
    A.rank = 1 ∧ (∀ i j, (i, j) ∈ mask → A i j = B i j) ∧
    nuclearNorm A = 5 ∧ nuclearNorm B = 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : (!![(1 : ℝ), 2; 2, 4] : M 2 2) = vecMulVec ![1, 2] ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply]
    have hl : (!![(1 : ℝ), 2; 2, 4] : M 2 2).rank ≠ 0 := by
      intro hz
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
      have h := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (Pi.single 0 1) 0) hz
      norm_num [mulVecLin_apply, mulVec_single] at h
    have hu := rank_vecMulVec_le (![1, 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ)
    rw [← he] at hu; omega
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact ((mem_mask _ _).mp h rfl).elim
  · apply (sq_eq_sq₀ (nuclearNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp
    norm_num [nuclearNorm_sq_two, det_fin_two]
  · apply (sq_eq_sq₀ (nuclearNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).mp
    norm_num [nuclearNorm_sq_two, det_fin_two]

end Matrix.CompletionCertificate

end
