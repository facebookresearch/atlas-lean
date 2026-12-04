/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DiscreteBernoulliPricing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MeasureTheory Set Finset
open scoped ENNReal

/-! # Clients for the discrete pricing boundary -/

example : anonymousPricingBenchmark (geometricBernoulli 0) = 0 := by
  apply le_antisymm _ zero_le
  apply (anonymousPricingBenchmark_le_iff _).mpr
  intro p _
  simp [expectedAnonymousRevenue_eq]

example : sequentialPostedPriceBenchmark (geometricBernoulli 0) = 0 := by
  apply le_antisymm _ zero_le
  unfold sequentialPostedPriceBenchmark
  exact iSup₂_le fun _ _ => by simp [sequentialPostedPriceRevenue_eq]

-- Acceptance at the lower buyer's atom matters at p = 4.
example : (∫ b, anonymousReceipt 4 b ∂Measure.pi (geometricBernoulli 2)) = 11 / 8 := by
  have hb (i : ℕ) := reciprocalBernoulli_real_apply (one_lt_geometricHigh i)
    (s := Iio (4 : ℝ)) measurableSet_Iio
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two]
  simp only [geometricBernoulli, hb]
  norm_num [geometricHigh, Fin.val_zero, Fin.val_one]

-- Offer 4 then 8: the second bidder is reached with probability 3/4.
example : sequentialPostedPriceRevenue (geometricBernoulli 2) 1
    (fun i => geometricHigh i) = 7 / 4 := by
  let σ : Equiv.Perm (Fin 2) := 1
  change sequentialPostedPriceRevenue (geometricBernoulli 2) σ _ = _
  rw [sequentialPostedPriceRevenue_eq, Fin.sum_univ_two]
  have h0 : univ.filter (fun j => σ.symm j < σ.symm 0) = ∅ := by
    ext j
    simp [σ, Equiv.Perm.one_def]
  have h1 : univ.filter (fun j => σ.symm j < σ.symm 1) = {0} := by
    ext j
    fin_cases j <;> simp [σ, Equiv.Perm.one_def]
  rw [h0, h1, Finset.prod_empty, Finset.prod_singleton]
  have hi (i : ℕ) := reciprocalBernoulli_real_apply (one_lt_geometricHigh i)
    (s := Ici (geometricHigh i)) measurableSet_Ici
  have ho (i : ℕ) := reciprocalBernoulli_real_apply (one_lt_geometricHigh i)
    (s := Iio (geometricHigh i)) measurableSet_Iio
  simp only [geometricBernoulli, hi, ho]
  norm_num [geometricHigh, Fin.val_zero, Fin.val_one]

example : (reciprocalBernoulliPrior 4 (by norm_num)).IsRevenueCurve
    (reciprocalBernoulliPolygon 4) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (reciprocalBernoulliPolygon 4) ∧
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (fun q => q * reciprocalBernoulliUpperQuantile 4 q) :=
  ⟨reciprocalBernoulliPrior_isRevenueCurve (by norm_num), reciprocalBernoulliPolygon_concave 4,
    reciprocalBernoulli_rawRevenue_not_concave (by norm_num)⟩

#print axioms reciprocalBernoulliPrior_mass_eq
#print axioms reciprocalBernoulliPrior_isRevenueCurve
#print axioms reciprocalBernoulliPolygon_concave
#print axioms reciprocalBernoulliUpperQuantile_isGreatest
#print axioms reciprocalBernoulli_rawRevenue_not_concave
#print axioms reciprocalBernoulli_not_absolutelyContinuous
#print axioms geometricBernoulli_polygonal_boundary
#print axioms geometricBernoulli_anonymousBenchmark_le
#print axioms geometricBernoulli_sequentialRevenue_ge
#print axioms exists_geometricBernoulli_highOffer_gt_mul_anonymous
#print axioms exists_geometricBernoulli_sequentialBenchmark_gt_mul_anonymous
