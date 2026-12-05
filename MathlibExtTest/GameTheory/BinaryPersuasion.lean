/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BinaryPersuasion
import Mathlib.Tactic

/-! Tests for Bayesian persuasion with a binary state.

The policy `π₁ = (2/3, 1/4)` at the prior `p = 1/4` sends `true` with probability `35/48` and
`false` with probability `13/48`, with posteriors `8/35` and `4/13`; for `O μ = μ²` its value is
`35/48 (8/35)² + 13/48 (4/13)² = 29/455`, below the full-disclosure value `1/4` and above the
no-disclosure value `1/16`. The relabelled policy `(1/4, 2/3)` at the prior `3/4` has the same
value for `μ ↦ (1 - μ)²`. The policy `(1/2, 1)` downplays but does not exaggerate, `(1, 1/2)`
exaggerates but does not downplay, and the uninformative `(1/3, 2/3)` does neither. At the prior
`0`, full disclosure sends `true` with probability `0` and the posterior after it is `0`. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.BinaryPersuasion

open MathlibExt.GameTheory.BinaryPersuasion

/-- The policy `(2/3, 1/4)`. -/
noncomputable def π₁ : Policy := ⟨2 / 3, 1 / 4, by norm_num, by norm_num⟩

example : π₁.prob true true = 2 / 3 ∧ π₁.prob false true = 1 / 3 ∧ π₁.prob true false = 3 / 4 ∧
    π₁.prob false false = 1 / 4 := by
  simp only [Policy.prob, π₁]
  norm_num

example : stateProb (1 / 4) true = 1 / 4 ∧ stateProb (1 / 4) false = 3 / 4 := by
  simp only [stateProb]
  norm_num

theorem signalProb_π₁ : signalProb (1 / 4) π₁ true = 35 / 48 ∧
    signalProb (1 / 4) π₁ false = 13 / 48 := by
  simp only [signalProb, Fintype.sum_bool, stateProb, Policy.prob, π₁]
  norm_num

theorem posterior_π₁ :
    posterior (1 / 4) π₁ true = 8 / 35 ∧ posterior (1 / 4) π₁ false = 4 / 13 := by
  rw [posterior, posterior, signalProb_π₁.1, signalProb_π₁.2]
  simp only [Policy.prob, π₁]
  norm_num

theorem value_π₁ : value (1 / 4) π₁ (fun μ => μ ^ 2) = 29 / 455 := by
  simp only [value, Fintype.sum_bool, signalProb_π₁.1, signalProb_π₁.2, posterior_π₁.1,
    posterior_π₁.2]
  norm_num

example : value (1 / 4) Policy.fullDisclosure (fun μ => μ ^ 2) = 1 / 4 := by
  rw [value_fullDisclosure]
  norm_num

/-- The policy `(1/3, 2/3)` discloses nothing; its value is `O(1/4) = 1/16`. -/
example : value (1 / 4) ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩ (fun μ => μ ^ 2) = 1 / 16 := by
  rw [value_of_isUninformative (by simp only [Policy.IsUninformative]; norm_num)]
  norm_num

example : ¬ π₁.IsUninformative := by
  simp only [Policy.IsUninformative, π₁]
  norm_num

example : Policy.fullDisclosure.stayTrue = 1 ∧ Policy.fullDisclosure.stayFalse = 1 :=
  ⟨rfl, rfl⟩

example : (⟨1, 1 / 2, by norm_num, by norm_num⟩ : Policy).IsExaggeration := rfl

example : ¬ π₁.IsExaggeration := by
  simp only [Policy.IsExaggeration, π₁]
  norm_num

example : (⟨1 / 2, 1, by norm_num, by norm_num⟩ : Policy).IsDownplay := rfl

example : ¬ π₁.IsDownplay := by
  simp only [Policy.IsDownplay, π₁]
  norm_num

example : π₁.swap.stayTrue = 1 / 4 ∧ π₁.swap.stayFalse = 2 / 3 := ⟨rfl, rfl⟩

/-- Relabelling: the swapped policy at the prior `3/4` has the same value for `μ ↦ (1 - μ)²`. -/
example : value (1 - 1 / 4) π₁.swap (fun μ => (1 - μ) ^ 2) = 29 / 455 := by
  rw [value_swap π₁ (fun μ => μ ^ 2), value_π₁]

/-- For the concave `O μ = μ (1 - μ)`, no policy beats disclosing nothing. -/
example : value (1 / 4) π₁ (fun μ => μ * (1 - μ)) ≤ 1 / 4 * (1 - 1 / 4) := by
  refine value_le_of_concaveOn ?_ (by norm_num) π₁
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The downplaying policy `(1/2, 1)` does not exaggerate, and the exaggerating policy `(1, 1/2)`
does not downplay. -/
example : ¬ (⟨1 / 2, 1, by norm_num, by norm_num⟩ : Policy).IsExaggeration ∧
    ¬ (⟨1, 1 / 2, by norm_num, by norm_num⟩ : Policy).IsDownplay := by
  simp only [Policy.IsExaggeration, Policy.IsDownplay]
  norm_num

/-- The uninformative policy `(1/3, 2/3)` neither exaggerates nor downplays. -/
example : ¬ (⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩ : Policy).IsExaggeration ∧
    ¬ (⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩ : Policy).IsDownplay := by
  simp only [Policy.IsExaggeration, Policy.IsDownplay]
  norm_num

/-- At the prior `0`, full disclosure sends `true` with probability `0`, and the posterior after
that signal is `0`. -/
example : signalProb 0 Policy.fullDisclosure true = 0 ∧
    posterior 0 Policy.fullDisclosure true = 0 := by
  simp [posterior, signalProb_true, Policy.fullDisclosure, Policy.prob]

end MathlibExtTest.GameTheory.BinaryPersuasion
