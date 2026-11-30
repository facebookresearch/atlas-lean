/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.StatisticalIndistinguishability

/-!
# Tests for statistical indistinguishability of distribution ensembles

Point masses at identical strings have zero gap; at distinct strings a singleton and its
complement give opposite gaps of magnitude one. We test lengths that grow with the index,
and a pair of ensembles that disagree only at index zero.
-/

namespace Cslib.Crypto.FrameworkTests

open MeasureTheory Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance

local instance : MeasurableSpace (List Bool) := ⊤

local notation "BitStringLaw" => @ProbabilityMeasure (List Bool) ⊤

private noncomputable def point (w : List Bool) : BitStringLaw :=
  ⟨Measure.dirac w, inferInstance⟩

private def w₀ (n : ℕ) : List Bool := List.replicate n false

private def w₁ (n : ℕ) : List Bool := true :: w₀ n

private theorem w₀_ne_w₁ (n : ℕ) : w₀ n ≠ w₁ n := by
  intro h
  have hl := congrArg List.length h
  simp [w₁] at hl

-- The singleton containing the first string has masses 1 and 0, respectively.
private theorem singleton_gap (n : ℕ) :
    (point (w₀ n)).toMeasure.real {w₀ n} - (point (w₁ n)).toMeasure.real {w₀ n} = 1 := by
  simp [point, Measure.dirac_real_apply, Ne.symm (w₀_ne_w₁ n)]

-- The complement has masses 0 and 1, respectively.
example (n : ℕ) :
    (point (w₀ n)).toMeasure.real ({w₀ n} : Set (List Bool))ᶜ -
      (point (w₁ n)).toMeasure.real ({w₀ n} : Set (List Bool))ᶜ = -1 := by
  simp [point, Measure.dirac_real_apply, Ne.symm (w₀_ne_w₁ n)]

-- A singleton separates the strings at every index, so every uniform bound is at least one.
example : ¬ StatisticalIndistinguishable (fun n => point (w₀ n)) (fun n => point (w₁ n)) := by
  intro h
  obtain ⟨e, he, hE⟩ := statisticalIndistinguishable_iff_exists_rat_bound.mp h
  apply not_negligibleAdv_const (δ := 1) one_pos
  refine (negligibleAdv_ratCast_iff.mpr he).mono fun n => ?_
  linarith only [hE n {w₀ n}, singleton_gap n]

-- The independently computed TV endpoints do not use the ensemble equivalence.
private theorem same_tv (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (point (w₀ n)).toMeasure = 0 :=
  totalVariationDist_self

private theorem distinct_tv (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (point (w₁ n)).toMeasure = 1 := by
  simpa [point, w₀_ne_w₁ n] using
    (@totalVariationDist_dirac (List Bool) ⊤ _ _ (w₀ n) (w₁ n))

private noncomputable def spikeLaw (n : ℕ) : BitStringLaw :=
  if n = 0 then point (w₁ n) else point (w₀ n)

example (n : ℕ) :
    totalVariationDist (point (w₀ n)).toMeasure (spikeLaw n).toMeasure =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simpa [spikeLaw, hn] using distinct_tv 0
  · simpa [spikeLaw, hn] using same_tv n

-- The error can be one at zero, but zero is a uniform bound from index one onward.
private theorem spike_indistinguishable :
    StatisticalIndistinguishable (fun n => point (w₀ n)) spikeLaw := by
  have he : NegligibleAdv (fun n : ℕ => ((if n = 0 then 1 else 0 : ℚ) : ℝ)) := by
    refine NegligibleAdv.of_eventually_le fun c => ⟨1, fun n hn => ?_⟩
    simp only [ite_eq_right (Nat.ne_of_gt hn), Rat.cast_zero]
    positivity
  refine statisticalIndistinguishable_iff_exists_rat_bound.mpr
    ⟨fun n => if n = 0 then 1 else 0, negligibleAdv_ratCast_iff.mp he, fun n E => ?_⟩
  by_cases hn : n = 0
  · simp only [ite_eq_left hn, Rat.cast_one]
    exact measureReal_le_one.trans (le_add_of_nonneg_left measureReal_nonneg)
  · simp [spikeLaw, hn]

-- Client uses of both directions, including a pair that is not pointwise equal.
example : StatisticalIndistinguishable (fun n => point (w₀ n)) (fun n => point (w₀ n)) := by
  apply statisticalIndistinguishable_iff_totalVariation.mpr
  simpa only [same_tv] using negligibleAdv_zero

example : NegligibleAdv (fun n =>
    totalVariationDist (point (w₀ n)).toMeasure (spikeLaw n).toMeasure) :=
  statisticalIndistinguishable_iff_totalVariation.mp spike_indistinguishable

end Cslib.Crypto.FrameworkTests
