/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrywise distance to the nearest singular matrix

An inverse maps a sign vector to a vector of maximal $\ell^1$-norm among inputs in the unit
cube. A singular perturbation must move some nonzero vector to the kernel; the cube bound
then gives a lower bound on the largest perturbed entry. An outer product of two sign vectors
attains it. Throughout, the matrix norm is the maximum absolute entry, not an operator norm.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.Elementwise

namespace Matrix
namespace EntrywiseRadius

variable {ι : Type*}

private def signVec (s : ι → Bool) (i : ι) : ℝ := if s i then 1 else -1
private noncomputable def oneSize [Fintype ι] (v : ι → ℝ) := ∑ i, |v i|
private noncomputable def chooseSign (v : ι → ℝ) (i : ι) : Bool := decide (0 ≤ v i)

private lemma sign_abs (s : ι → Bool) (i : ι) : |signVec s i| = 1 := by
  cases h : s i <;> simp [signVec, h]

private lemma sign_absorb (v : ι → ℝ) (i : ι) : signVec (chooseSign v) i * v i = |v i| := by
  by_cases h : 0 ≤ v i <;> simp [signVec, chooseSign, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

variable [Fintype ι]

-- First sign the output, then sign the resulting row vector. The second sign choice puts
-- the input at a vertex of the cube without decreasing the pairing.
private lemma box_bound (B : Matrix ι ι ℝ) (K : ℝ) (hs : ∀ t, oneSize (B *ᵥ signVec t) ≤ K)
    {d : ℝ} (hd : 0 ≤ d) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ d) : oneSize (B *ᵥ z) ≤ d * K := by
  let y := signVec (chooseSign (B *ᵥ z))
  let w := y ᵥ* B
  let t := chooseSign w
  have h1 : oneSize (B *ᵥ z) = w ⬝ᵥ z := by
    rw [← dotProduct_mulVec]
    simp only [dotProduct, oneSize, y, sign_absorb]
  have h2 : oneSize w = y ⬝ᵥ (B *ᵥ signVec t) := by
    rw [dotProduct_mulVec]
    change (∑ i, |w i|) = ∑ i, w i * signVec (chooseSign w) i
    simp only [mul_comm _ (signVec _ _), sign_absorb]
  have h3 (i : ι) : w i * z i ≤ d * |w i| := by
    calc w i * z i ≤ |w i * z i| := le_abs_self _
         _ = |w i| * |z i| := abs_mul ..
         _ ≤ |w i| * d := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
         _ = _ := mul_comm ..
  have h4 (i : ι) : y i * (B *ᵥ signVec t) i ≤ |(B *ᵥ signVec t) i| := by
    calc _ ≤ |y i * (B *ᵥ signVec t) i| := le_abs_self _
         _ = _ := by rw [abs_mul, sign_abs, one_mul]
  calc oneSize (B *ᵥ z) = w ⬝ᵥ z := h1
       _ ≤ d * oneSize w := by rw [oneSize, Finset.mul_sum]; exact sum_le_sum fun i _ ↦ h3 i
       _ ≤ d * K := by
         rw [h2]
         exact mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ ↦ h4 i).trans (hs t)) hd

private lemma size_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < oneSize x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (abs_pos.mpr hi) (single_le_sum (fun j _ ↦ abs_nonneg (x j)) (mem_univ i))

variable [DecidableEq ι]

private lemma singular_lower_bound (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) (K : ℝ) (hK : 0 < K)
    (hs : ∀ t, oneSize (A⁻¹ *ᵥ signVec t) ≤ K) (E : Matrix ι ι ℝ) (he : (A + E).det = 0) :
    K⁻¹ ≤ ‖E‖ := by
  obtain ⟨x, hx, h0⟩ := (A + E).exists_mulVec_eq_zero_iff.mpr he
  let z := A *ᵥ x
  have hz : z = -(E *ᵥ x) := by rw [add_mulVec] at h0; exact eq_neg_of_add_eq_zero_left h0
  have hb (i : ι) : |z i| ≤ ‖E‖ * oneSize x := by
    rw [hz, Pi.neg_apply, abs_neg]
    calc |∑ j, E i j * x j| ≤ ∑ j, |E i j * x j| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ j, ‖E‖ * |x j| := by
           apply sum_le_sum; intro j _; rw [abs_mul]
           exact mul_le_mul_of_nonneg_right E.norm_apply_le_norm (abs_nonneg _)
         _ = _ := by rw [oneSize, Finset.mul_sum]
  have h := box_bound A⁻¹ K hs (mul_nonneg (norm_nonneg _) (size_pos hx).le) z hb
  have hback : A⁻¹ *ᵥ z = x := by
    dsimp only [z]; rw [mulVec_mulVec, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), one_mulVec]
  rw [hback] at h
  apply (inv_le_iff_one_le_mul₀ hK).mpr
  apply le_of_mul_le_mul_left _ (size_pos hx)
  linarith only [h, show ‖E‖ * oneSize x * K = oneSize x * (‖E‖ * K) by ring]

end EntrywiseRadius

open EntrywiseRadius in
/-- **Poljak–Rohn entrywise regularity radius.**
For an invertible real square matrix $A$ of positive order, the smallest entrywise norm of a
perturbation $E$ making $A+E$ singular is $1/\max_{s\in\{-1,1\}^n}\|A^{-1}s\|_1$. The matrix
norm is $\max_{i,j}|E_{ij}|$. Both extrema are attained, and $E$ can be chosen of rank one.

Source: stated in D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a
not a priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136
(https://doi.org/10.13001/1081-3810.3749), read in arXiv:1806.09988v1, (1), (4)–(5), pp. 2–3
(https://arxiv.org/pdf/1806.09988v1#page=2). They attribute the formula, including its
specialization to uniform entry bounds, to S. Poljak and J. Rohn [18]; that paper was not read.
The explicit rank-one attaining perturbation is derived here. -/
theorem entrywise_regularity_radius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) :
    let g (s : ι → Bool) := ∑ i, |(A⁻¹ *ᵥ (fun j ↦ if s j then (1 : ℝ) else -1)) i|
    ∃ s, (∀ t, g t ≤ g s) ∧
      IsLeast {d : ℝ | ∃ E : Matrix ι ι ℝ, (A + E).det = 0 ∧ ‖E‖ = d} (g s)⁻¹ ∧
      ∃ E : Matrix ι ι ℝ, E.rank = 1 ∧ (A + E).det = 0 ∧ ‖E‖ = (g s)⁻¹ := by
  classical
  let g (s : ι → Bool) := oneSize (A⁻¹ *ᵥ signVec s)
  obtain ⟨s, _, hs⟩ := exists_max_image univ g univ_nonempty
  let x := A⁻¹ *ᵥ signVec s
  have hAx : A *ᵥ x = signVec s := by
    dsimp only [x]; rw [mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), one_mulVec]
  let i₀ : ι := Classical.arbitrary ι
  have hx : x ≠ 0 := by
    intro he
    rw [he, mulVec_zero] at hAx
    have h := congrFun hAx i₀
    have h' := sign_abs s i₀
    rw [← h] at h'
    norm_num at h'
  have hg : 0 < g s := size_pos hx
  let t := chooseSign x
  let E := vecMulVec (fun i ↦ -(g s)⁻¹ * signVec s i) (signVec t)
  have he (i j : ι) : |E i j| = (g s)⁻¹ := by
    dsimp only [E, vecMulVec_apply]
    rw [abs_mul, abs_mul, sign_abs, sign_abs, abs_neg, abs_inv, abs_of_pos hg]; ring
  have hnorm : ‖E‖ = (g s)⁻¹ := by
    apply le_antisymm
    · apply (Matrix.norm_le_iff (inv_pos.mpr hg).le).mpr
      intro i j; rw [Real.norm_eq_abs, he]
    · have h := E.norm_apply_le_norm (i := i₀) (j := i₀)
      rwa [Real.norm_eq_abs, he] at h
  have hr : E.rank = 1 := by
    have hle : E.rank ≤ 1 := rank_vecMulVec_le ..
    have hne : E ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; linarith [inv_pos.mpr hg]
    have hpos : E.rank ≠ 0 := by
      intro h0
      have hb : LinearMap.range E.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hl := LinearMap.range_eq_bot.mp hb
      apply hne
      apply Matrix.toLin'.injective
      exact hl.trans (by simp)
    omega
  have hsing : (A + E).det = 0 := by
    apply (A + E).exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hx, ?_⟩
    rw [add_mulVec, hAx]; ext i
    change signVec s i + (∑ j, (-(g s)⁻¹ * signVec s i * signVec t j) * x j) = 0
    simp only [mul_assoc, ← Finset.mul_sum, t, sign_absorb]
    change signVec s i + -(g s)⁻¹ * (signVec s i * g s) = 0
    field_simp [ne_of_gt hg]; ring
  have hmax (t : ι → Bool) := hs t (mem_univ t)
  exact ⟨s, hmax, ⟨⟨E, hsing, hnorm⟩, fun d ⟨F, hF, hd⟩ ↦
    hd ▸ singular_lower_bound A ha _ hg hmax F hF⟩, E, hr, hsing, hnorm⟩

end Matrix
