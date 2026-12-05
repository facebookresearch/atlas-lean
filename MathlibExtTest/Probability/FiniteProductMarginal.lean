/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteProductMarginal
import Mathlib.Tactic

/-! Tests for marginals and products of marginals on a finite product space:

* the marginals of the perfectly linked distribution on two biallelic sites (mass `1/2` on each
  of the types `(true, true)` and `(false, false)`), computed from the definition;
* the product of its two one-site marginals is `1/4` at every point (the uniform distribution),
  and has total mass `1`;
* a marginal of a marginal, and the marginal of a product weight `x ↦ a(x₀) b(x₁)`.
-/

open Finset

namespace MathlibExtTest.Probability.FiniteProductMarginal

open MathlibExt.Probability.FiniteProductMarginal

-- A sum over the four types of two biallelic sites.
theorem sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ y, f y = f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]

/-- The perfectly linked distribution on two biallelic sites. -/
def linked : (Fin 2 → Bool) → ℚ := fun x => if x 0 = x 1 then 1 / 2 else 0

example : ∑ y, linked y = 1 := by
  rw [sum_fin_two_bool]
  norm_num [linked]

example : marginalAt {0} linked ![true, false] = 1 / 2 := by
  rw [marginalAt, sum_filter, sum_fin_two_bool]
  norm_num [linked]

example : marginalAt {1} linked ![true, false] = 1 / 2 := by
  rw [marginalAt, sum_filter, sum_fin_two_bool]
  norm_num [linked]

example : marginalAt {0, 1} linked ![true, false] = 0 := by
  rw [marginalAt, sum_filter, sum_fin_two_bool]
  norm_num [linked]

example : marginalAt univ linked = linked := marginalAt_univ linked

example (x : Fin 2 → Bool) : marginalAt ∅ linked x = 1 := by
  rw [marginalAt_empty, sum_fin_two_bool]
  norm_num [linked]

-- The product of the one-site marginals of the perfectly linked distribution is `1/4` at every
-- point: it is the uniform distribution.
example (x : Fin 2 → Bool) :
    ∏ A ∈ ({{0}, {1}} : Finset (Finset (Fin 2))), marginalAt A linked x = 1 / 4 := by
  rw [prod_pair (by decide)]
  simp only [marginalAt, sum_filter, sum_fin_two_bool]
  cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [linked, h0, h1]

-- It has total mass `(∑ linked) ^ 2 = 1`.
example : ∑ x, ∏ A ∈ ({{0}, {1}} : Finset (Finset (Fin 2))), marginalAt A linked x = 1 := by
  have hdisj : ((({{0}, {1}} : Finset (Finset (Fin 2)))) :
      Set (Finset (Fin 2))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact absurd rfl hAB | decide
  rw [sum_prod_marginalAt hdisj (fun i => ⟨{i}, by fin_cases i <;> simp, by simp⟩),
    sum_fin_two_bool]
  norm_num [linked]

-- Marginalising to `{0, 1}` and then to `{1}`.
example (p : (Fin 2 → Bool) → ℚ) (x : Fin 2 → Bool) :
    marginalAt {1} (marginalAt {0, 1} p) x = marginalAt {1} p x := by
  rw [marginalAt_marginalAt (fun i => Or.inl (by fin_cases i <;> simp))]
  congr 1

-- The marginal of a product weight on the first site.
example (a b : Bool → ℚ) (x : Fin 2 → Bool) :
    marginalAt {0} (fun y => a (y 0) * b (y 1)) x = a (x 0) * ∑ c, b c := by
  have hf : DependsOn (fun y : Fin 2 → Bool => a (y 0)) (({0} : Finset (Fin 2)) : Set (Fin 2)) :=
    fun y y' h => by
      change a (y 0) = a (y' 0)
      rw [h 0 (by simp)]
  have hg : DependsOn (fun y : Fin 2 → Bool => b (y 1)) (({1} : Finset (Fin 2)) : Set (Fin 2)) :=
    fun y y' h => by
      change b (y 1) = b (y' 1)
      rw [h 1 (by simp)]
  rw [show (fun y : Fin 2 → Bool => a (y 0) * b (y 1)) =
      (fun y => a (y 0)) * fun y => b (y 1) from rfl,
    marginalAt_mul hf hg (fun i => by fin_cases i <;> simp) (by decide),
    show ({0} : Finset (Fin 2)) ∪ {0}ᶜ = univ by decide,
    show ({0} : Finset (Fin 2)) ∪ {1}ᶜ = {0} by decide, marginalAt_univ]
  congr 1
  rw [marginalAt, sum_filter, sum_fin_two_bool, Fintype.sum_bool]
  cases h : x 0 <;> simp [h, add_comm]

end MathlibExtTest.Probability.FiniteProductMarginal
