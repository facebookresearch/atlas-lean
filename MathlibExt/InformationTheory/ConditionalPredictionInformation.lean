/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.Pinsker
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real
open MathlibExt.InformationTheory.Pinsker (csiszar_kullback_pinsker_of_support)

/-- **A finite-statistic form of Tao's conditional prediction inequality.** Take a joint probability
law $w$ of finite observations $X,Z$ and a finite response $Y$ whose law given $(x,z)$ is a
probability row $K_x$ independent of $z$. For any statistic $v(Y)$ in the closed unit ball of a real
normed space, the mean squared norm of the difference between its conditional means given $X$ and
given $Z$ is at most $2I(Y;X\mid Z)$ in nats. Here the latter information is the mean KL divergence
from $K_x$ to the response law given $z$; terms at zero joint or response mass contribute zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.4, Corollary 7.11 and (7.28), p. 127. The corollary predicts the bounded
response itself and uses its conditional mutual information. Here the predictions are of $v(Y)$,
but the information is that of $Y$. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_prediction_information {X Z Y E : Type*} [Fintype X] [Fintype Z]
    [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E] (w : X → Z → ℝ) (K : X → Y → ℝ)
    (hw : ∀ x z, 0 ≤ w x z) (wn : ∑ z, ∑ x, w x z = 1) (hk : ∀ x y, 0 ≤ K x y)
    (kn : ∀ x, ∑ y, K x y = 1) (v : Y → E) (hv : ∀ y, ‖v y‖ ≤ 1) :
    let b := fun z => ∑ x, w x z
    let L := fun z y => (∑ x, w x z * K x y) / b z
    let mean := fun (p : Y → ℝ) => ∑ y, p y • v y
    (∑ z, b z = 1) ∧ (∑ z, ∑ x, w x z * ‖mean (K x) - mean (L z)‖ ^ 2) ≤
      2 * ∑ z, ∑ x, w x z * ∑ y, K x y * log (K x y / L z y) := by
  classical
  intro b L mean
  refine ⟨wn,?_⟩; rw [mul_sum]; apply sum_le_sum; intro z _; rw [mul_sum]; apply sum_le_sum
  intro x _; rcases (hw x z).eq_or_lt with h | pos
  · simp [← h]
  have bz : 0 < b z := pos.trans_le (single_le_sum (fun j (_ : j ∈ univ) => hw j z) (mem_univ x))
  have nn y : 0 ≤ L z y := div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw _ _) (hk _ _)) bz.le
  have total : ∑ y, L z y = 1 := by
    dsimp only [L]; rw [← sum_div,sum_comm]; simp_rw [← mul_sum,kn,mul_one]; exact div_self bz.ne'
  have ac y (h : L z y = 0) : K x y = 0 := by
    have h0 := (div_eq_zero_iff.mp h).resolve_right bz.ne'
    have le := single_le_sum (fun j (_ : j ∈ univ) => mul_nonneg (hw j z) (hk j y)) (mem_univ x)
    rw [h0] at le
    exact (mul_eq_zero.mp (le.antisymm (mul_nonneg pos.le (hk _ _)))).resolve_left pos.ne'
  have dist : ‖mean (K x)-mean (L z)‖ ≤ ∑ y, |K x y - L z y| := by
    dsimp [mean]; rw [← sum_sub_distrib]; simp_rw [← sub_smul]
    apply (norm_sum_le _ _).trans; apply sum_le_sum; intro y _
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hv y)
  have bd := (sq_le_sq' (by linarith [norm_nonneg (mean (K x)-mean (L z))]) dist).trans
    (csiszar_kullback_pinsker_of_support _ _ (hk x) nn (kn x) total ac)
  nlinarith [mul_le_mul_of_nonneg_left bd pos.le]

end InformationTheory
