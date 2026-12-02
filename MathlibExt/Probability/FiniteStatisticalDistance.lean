/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Product and joint masses for finite statistical distance

Products, revealed-sample joints, and mixtures preserve nonnegativity and unit mass under the
respective hypotheses. For the existing half-`L¹` distance `MarkovMixing.tvDist`, we prove the
shared-sample identity, the bounded-score inequality, and the overlap formula.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

namespace MathlibExt.Probability.FiniteStatisticalDistance

/-- The mass of a tuple in a product of finite laws, with the empty product equal to one. -/
noncomputable def productMass {ι : Type*} {A : ι → Type*} [Fintype ι]
    (p : (i : ι) → A i → ℝ) (x : (i : ι) → A i) : ℝ :=
  ∏ i, p i (x i)

/-- Products of nonnegative masses are nonnegative. -/
theorem productMass_nonneg {ι : Type*} {A : ι → Type*} [Fintype ι]
    {p : (i : ι) → A i → ℝ} (hp : ∀ i a, 0 ≤ p i a) (x : (i : ι) → A i) :
    0 ≤ productMass p x :=
  Finset.prod_nonneg fun i _ => hp i (x i)

/-- The product of unit-mass families has total mass one. -/
theorem sum_productMass_eq_one {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {p : (i : ι) → A i → ℝ} (hp : ∀ i, (∑ a, p i a) = 1) :
    (∑ x, productMass p x) = 1 := by
  change (∑ x : (i : ι) → A i, ∏ i, p i (x i)) = 1
  rw [← Fintype.prod_sum]
  simp only [hp, Finset.prod_const_one]

/-- The joint mass of a revealed sample `s` of mass `π s` and a conditional outcome of mass
`K s a`. In particular a zero-mass sample contributes zero regardless of its conditional law. -/
noncomputable def sharedMass {σ α : Type*} (π : σ → ℝ) (K : σ → α → ℝ) (x : σ × α) : ℝ :=
  π x.1 * K x.1 x.2

/-- The outcome mass when a sample drawn from `π` is not revealed. -/
noncomputable def mixtureMass {σ α : Type*} [Fintype σ] (π : σ → ℝ) (K : σ → α → ℝ)
    (a : α) : ℝ :=
  ∑ s, π s * K s a

private theorem sum_weighted_row {σ α : Type*} [Fintype α] {π : σ → ℝ} {K : σ → α → ℝ}
    (hK : ∀ s, (∑ a, K s a) = 1) (s : σ) : (∑ a, π s * K s a) = π s := by
  rw [← Finset.mul_sum, hK s, mul_one]

/-- Nonnegative sample and conditional masses give a nonnegative joint mass. -/
theorem sharedMass_nonneg {σ α : Type*} {π : σ → ℝ} {K : σ → α → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hK : ∀ s a, 0 ≤ K s a) (x : σ × α) : 0 ≤ sharedMass π K x :=
  mul_nonneg (hπ x.1) (hK x.1 x.2)

/-- Unit-mass sample and conditional families give a joint mass with total one. -/
theorem sum_sharedMass_eq_one {σ α : Type*} [Fintype σ] [Fintype α]
    {π : σ → ℝ} {K : σ → α → ℝ} (hπ : (∑ s, π s) = 1)
    (hK : ∀ s, (∑ a, K s a) = 1) : (∑ x, sharedMass π K x) = 1 := by
  rw [Fintype.sum_prod_type]
  simpa only [sharedMass, sum_weighted_row hK] using hπ

/-- Nonnegative sample and conditional masses give a nonnegative mixture mass. -/
theorem mixtureMass_nonneg {σ α : Type*} [Fintype σ] {π : σ → ℝ} {K : σ → α → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hK : ∀ s a, 0 ≤ K s a) (a : α) : 0 ≤ mixtureMass π K a :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hπ s) (hK s a)

/-- Unit-mass sample and conditional families give an outcome mixture with total mass one. -/
theorem sum_mixtureMass_eq_one {σ α : Type*} [Fintype σ] [Fintype α]
    {π : σ → ℝ} {K : σ → α → ℝ} (hπ : (∑ s, π s) = 1)
    (hK : ∀ s, (∑ a, K s a) = 1) : (∑ a, mixtureMass π K a) = 1 := by
  simp only [mixtureMass]
  rw [Finset.sum_comm]
  simpa only [sum_weighted_row hK] using hπ

/-- For common nonnegative sample weights, the distance of the two joint masses is the
weighted sum of their conditional distances. No normalization is needed. -/
theorem tvDist_sharedMass {σ α : Type*} [Fintype σ] [Fintype α] {π : σ → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (K L : σ → α → ℝ) :
    tvDist (sharedMass π K) (sharedMass π L) = ∑ s, π s * tvDist (K s) (L s) := by
  rw [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type]
  have h (s : σ) : (∑ a, |sharedMass π K (s, a) - sharedMass π L (s, a)|) =
      π s * ∑ a, |K s a - L s a| := by
    simp only [sharedMass, ← mul_sub, abs_mul, abs_of_nonneg (hπ s), Finset.mul_sum]
  simp_rw [h, tvDist_eq_sum_abs_sub_div_two]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A score bounded in absolute value by `B` changes its finite weighted sum by at most
`2 * B` times the distance between the weights. The weights need not be normalized. -/
theorem abs_score_difference_le {α : Type*} [Fintype α] (p q g : α → ℝ) {B : ℝ}
    (hB : ∀ a, |g a| ≤ B) :
    |(∑ a, p a * g a) - ∑ a, q a * g a| ≤ 2 * B * tvDist p q := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ a, |(p a - q a) * g a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, B * |p a - q a| := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB a) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, tvDist_eq_sum_abs_sub_div_two]
      ring

/-- For two finite families with total mass one, the sum of pointwise minima is one minus
half the sum of absolute differences. Nonnegativity is not needed for the identity. -/
theorem sum_min_eq_one_sub_tvDist {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : (∑ a, p a) = 1) (hq : (∑ a, q a) = 1) :
    (∑ a, min (p a) (q a)) = 1 - tvDist p q := by
  have h (a : α) : min (p a) (q a) = (p a + q a - |p a - q a|) / 2 := by
    rcases le_total (p a) (q a) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq,
    tvDist_eq_sum_abs_sub_div_two]
  ring

end MathlibExt.Probability.FiniteStatisticalDistance
