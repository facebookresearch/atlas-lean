/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite total variation and products

Finite total variation is half the sum of absolute differences. For independent products it
is bounded by one minus the product of the coordinate overlaps, hence also by the sum of
coordinate distances. The same sum bound can be averaged over a shared revealed sample.
We also give a squared-distance bound for revealing an index and a convexity bound for hiding it.
-/

@[expose] public section

namespace MathlibExt.Probability.FiniteStatisticalDistance

open MathlibExt.Probability.MarkovMixing (tvDist)

/-- Adding an independent factor with finite nonnegative masses `π` of total mass one leaves
finite total variation unchanged. The two masses `p` and `q` are on the same finite type. -/
theorem tvDist_sharedMass_const {σ α : Type*} [Fintype σ] [Fintype α]
    {π : σ → ℝ} (hπ : ∀ s, 0 ≤ π s) (hπsum : ∑ s, π s = 1) (p q : α → ℝ) :
    tvDist (sharedMass π fun _ => p) (sharedMass π fun _ => q) = tvDist p q := by
  rw [tvDist_sharedMass hπ, ← Finset.sum_mul, hπsum, one_mul]

private theorem sum_sub_prod_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    1 - (∏ i ∈ s, f i) ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hs : 0 ≤ 1 - ∏ j ∈ s, f j :=
      sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ => h₀ j) (fun j _ => h₁ j))
    calc
      1 - f i * ∏ j ∈ s, f j = (1 - f i) + f i * (1 - ∏ j ∈ s, f j) := by ring
      _ ≤ (1 - f i) + (1 - ∏ j ∈ s, f j) := by
        gcongr
        exact mul_le_of_le_one_left hs (h₁ i)
      _ ≤ _ := add_le_add_right ih _

/-- **Overlap bound for independent products.** For two families of nonnegative probability
masses `p i` and `q i`, each on a finite type, the total variation of their product laws is at
most one minus the product of the coordinate overlaps. The overlap of two masses is the sum
of their pointwise minima, equal to one minus their finite total variation. -/
theorem tvDist_productMass_le_one_sub_prod {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] (p q : (i : ι) → A i → ℝ)
    (hp₀ : ∀ i a, 0 ≤ p i a) (hp₁ : ∀ i, (∑ a, p i a) = 1)
    (hq₀ : ∀ i a, 0 ≤ q i a) (hq₁ : ∀ i, (∑ a, q i a) = 1) :
    tvDist (productMass p) (productMass q) ≤ 1 - ∏ i, (1 - tvDist (p i) (q i)) := by
  have hl (x : (i : ι) → A i) :
      (∏ i, min (p i (x i)) (q i (x i))) ≤ min (productMass p x) (productMass q x) := by
    refine le_min ?_ ?_
    · exact Finset.prod_le_prod₀ (fun i _ => le_min (hp₀ i _) (hq₀ i _))
        (fun _ _ => min_le_left _ _)
    · exact Finset.prod_le_prod₀ (fun i _ => le_min (hp₀ i _) (hq₀ i _))
        (fun _ _ => min_le_right _ _)
  have hs : (∑ x : (i : ι) → A i, ∏ i, min (p i (x i)) (q i (x i))) ≤
      ∑ x, min (productMass p x) (productMass q x) :=
    Finset.sum_le_sum fun x _ => hl x
  rw [← Fintype.prod_sum (fun i (a : A i) => min (p i a) (q i a)),
    sum_min_eq_one_sub_tvDist (sum_productMass_eq_one hp₁) (sum_productMass_eq_one hq₁)] at hs
  simp_rw [fun i => sum_min_eq_one_sub_tvDist (hp₁ i) (hq₁ i)] at hs
  linarith

/-- **Total variation of independent products.** For two families of nonnegative probability
masses `p i` and `q i`, each on a finite type, the distance between their product laws is at
most the sum of the marginal distances. The index set may be empty. -/
theorem tvDist_productMass_le_sum {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] (p q : (i : ι) → A i → ℝ)
    (hp₀ : ∀ i a, 0 ≤ p i a) (hp₁ : ∀ i, (∑ a, p i a) = 1)
    (hq₀ : ∀ i a, 0 ≤ q i a) (hq₁ : ∀ i, (∑ a, q i a) = 1) :
    tvDist (productMass p) (productMass q) ≤ ∑ i, tvDist (p i) (q i) := by
  apply (tvDist_productMass_le_one_sub_prod p q hp₀ hp₁ hq₀ hq₁).trans
  have hs₀ (i : ι) : 0 ≤ 1 - tvDist (p i) (q i) := by
    rw [← sum_min_eq_one_sub_tvDist (hp₁ i) (hq₁ i)]
    exact Finset.sum_nonneg fun a _ => le_min (hp₀ i a) (hq₀ i a)
  have hs₁ (i : ι) : 1 - tvDist (p i) (q i) ≤ 1 := by
    apply sub_le_self
    rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
    positivity
  simpa only [sub_sub_cancel] using sum_sub_prod_bound Finset.univ _ hs₀ hs₁

/-- For repeated draws from either of two finite probability masses, the total variation of
`k` independent draws is at most `k` times the one-draw distance, including `k = 0`. -/
theorem tvDist_productMass_const_le {α : Type*} [Fintype α] (k : ℕ) (p q : α → ℝ)
    (hp₀ : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hq₀ : ∀ a, 0 ≤ q a) (hq₁ : ∑ a, q a = 1) :
    tvDist (productMass (fun _ : Fin k => p)) (productMass (fun _ : Fin k => q)) ≤
      (k : ℝ) * tvDist p q := by
  simpa using tvDist_productMass_le_sum (fun _ : Fin k => p) (fun _ : Fin k => q)
    (fun _ => hp₀) (fun _ => hp₁) (fun _ => hq₀) (fun _ => hq₁)

/-- If the same finite sample is revealed under both laws and, conditional on that sample,
each law is a product of finite probability masses, their joint total variation is bounded
by the sample-weighted sum of the conditional coordinate distances. -/
theorem tvDist_sharedMass_productMass_le {σ ι : Type*} {A : ι → Type*} [Fintype σ]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] {π : σ → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (p q : σ → (i : ι) → A i → ℝ)
    (hp₀ : ∀ s i a, 0 ≤ p s i a) (hp₁ : ∀ s i, (∑ a, p s i a) = 1)
    (hq₀ : ∀ s i a, 0 ≤ q s i a) (hq₁ : ∀ s i, (∑ a, q s i a) = 1) :
    tvDist (sharedMass π fun s => productMass (p s)) (sharedMass π fun s => productMass (q s)) ≤
      ∑ s, π s * ∑ i, tvDist (p s i) (q s i) := by
  rw [tvDist_sharedMass hπ]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (tvDist_productMass_le_sum (p s) (q s) (hp₀ s) (hp₁ s) (hq₀ s) (hq₁ s)) (hπ s)

/-- For a shared sample of nonnegative weights summing to one, the squared joint distance is
at most the weighted sum of the squared conditional distances. Conditional weights need not
be normalized for this Jensen bound. -/
theorem tvDist_sharedMass_sq_le {σ α : Type*} [Fintype σ] [Fintype α] {π : σ → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hπsum : ∑ s, π s = 1) (K L : σ → α → ℝ) :
    tvDist (sharedMass π K) (sharedMass π L) ^ 2 ≤ ∑ s, π s * tvDist (K s) (L s) ^ 2 := by
  rw [tvDist_sharedMass hπ]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := π) (g := fun s => π s * tvDist (K s) (L s) ^ 2)
    (r := fun s => π s * tvDist (K s) (L s))
    (fun s _ => hπ s) (fun s _ => mul_nonneg (hπ s) (sq_nonneg _))
    (fun s _ => by rw [mul_pow, pow_two, mul_assoc])
  simpa only [hπsum, one_mul] using h

/-- Hiding a shared index in a mixture cannot increase the distance to a fixed law beyond
the weighted average of the component distances. The component weights may be signed. -/
theorem tvDist_mixtureMass_le {σ α : Type*} [Fintype σ] [Fintype α] {π : σ → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (hπsum : ∑ s, π s = 1) (K : σ → α → ℝ) (q : α → ℝ) :
    tvDist (mixtureMass π K) q ≤ ∑ s, π s * tvDist (K s) q := by
  simp_rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  have hrow (a : α) : mixtureMass π K a - q a = ∑ s, π s * (K s a - q a) := by
    simp only [mixtureMass, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπsum, one_mul]
  have hcol (a : α) : |mixtureMass π K a - q a| ≤ ∑ s, π s * |K s a - q a| := by
    rw [hrow]
    simpa only [abs_mul, abs_of_nonneg (hπ _)] using
      Finset.abs_sum_le_sum_abs (fun s => π s * (K s a - q a)) Finset.univ
  calc
    _ ≤ (∑ a, ∑ s, π s * |K s a - q a|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hcol a) (by norm_num)
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, mul_div_assoc]

end MathlibExt.Probability.FiniteStatisticalDistance
