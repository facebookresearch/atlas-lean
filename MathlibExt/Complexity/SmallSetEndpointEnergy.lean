/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real Filter Set
open scoped BigOperators Topology

private lemma geom (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (k : ℕ) : 1-r^k ≤ k*(1-r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]; push_cast
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr hr.2)
      (sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2 : r^k ≤ 1))]

/-- **Small-set retention yields a logarithmic lower bound on edge energy.**
Let $f$ be a zero-one score on the uniform cube, with mean $a$. For $0\le r<1$, the
quantity $(a-a^{2/(1+r)})/(1-r)$ is at most the total influence of $f$. For its sign
encoding $g=1-2f$ this implies $2a\log(1/a)\le I[g]$. The entropy term is zero for an
empty event, and the full event is included as well.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.25(a–b), p. 320, which asks for the logarithmic influence
bound and its derivation by differentiating small-set expansion. The version for the sign
encoding of any event of mass α (not necessarily the smaller class) on a uniform cube, including
empty and full classes, is proved here from the existing small-set bound; no sharp base-two
isoperimetry is claimed. -/
theorem small_set_endpoint_energy {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :
    let a := 𝔼 x, f x
    let g := fun x => 1 - 2*f x
    (∀ r ∈ Ico (0 : ℝ) 1, (a-a^(2/(1+r)))/(1-r) ≤ boolTotalInfluence f) ∧
      2*a*log (1/a) ≤ boolTotalInfluence g := by
  intro a g
  have nonneg : 0 ≤ a := expect_nonneg fun x _ => by rcases hf x with h|h <;> simp [h]
  have atOne : boolNoiseStab 1 f = a := by
    rw [boolNoiseStab_one]; apply expect_congr rfl; intro x _; rcases hf x with h|h <;> simp [h]
  have finite (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      (a-a^(2/(1+r)))/(1-r) ≤ boolTotalInfluence f := by
    apply (div_le_iff₀ (sub_pos.mpr hr.2)).mpr
    have sse := boolNoiseStab_le_rpow_of_indicator hr.1 hr.2.le hf
    change boolNoiseStab r f ≤ a^(2/(1+r)) at sse
    apply le_trans (sub_le_sub_left sse a)
    rw [← atOne, boolNoiseStab_eq_sum, boolNoiseStab_eq_sum,boolTotalInfluence_eq_sum_card_mul_sq,
      ← sum_sub_distrib,sum_mul]; apply sum_le_sum; intro S _; simp only [one_pow,one_mul]
    have h := mul_le_mul_of_nonneg_right (geom r ⟨hr.1,hr.2.le⟩ S.card)
      (sq_nonneg (boolFourierCoeff n f S))
    linarith only [h]
  have scale : boolTotalInfluence g = 4*boolTotalInfluence f := by
    dsimp only [boolTotalInfluence]; rw [mul_sum]; apply sum_congr rfl; intro i _
    dsimp only [boolInfluence]; rw [mul_expect]; apply expect_congr rfl; intro x _; dsimp [g]; ring
  refine ⟨finite, ?_⟩; rw [scale]
  rcases nonneg.eq_or_lt with zero|pos
  · rw [← zero]; simpa only [mul_zero,zero_mul] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (boolTotalInfluence_nonneg f)
  · let F := fun r : ℝ => a^(2/(1+r))
    have df : HasDerivAt F (-(a*log a)/2) 1 := by
      have h := HasDerivAt.const_rpow pos ((hasDerivAt_const (1:ℝ) (2:ℝ)).div
        ((hasDerivAt_id (1:ℝ)).const_add 1) (by norm_num))
      convert h using 1 <;> norm_num [F]; ring
    have bound : -(a*log a)/2 ≤ boolTotalInfluence f := by
      apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp df).1
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0 : ℝ)<1))] with r hr h0
      have h := finite r ⟨le_of_lt h0,hr⟩
      rw [slope_def_field]; dsimp [F]; norm_num
      convert h using 1; rw [← neg_div_neg_eq]; ring_nf
    rw [one_div,Real.log_inv]; linarith only [bound]

end BooleanCube
