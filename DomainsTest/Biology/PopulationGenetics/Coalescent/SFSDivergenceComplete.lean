/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SFSDivergenceComplete

/-!
# Tests for `SFSDivergenceComplete`

Positive nonzero checks for all six proved theorems (`firstCoalMean_eq_density`,
`classLength_representation`, `klDiv_siteLaw_le_relativeLength`, `constant_lengths`,
`bottleneck_length_bounds`, `klDiv_siteLaw_bottleneck_le`) and a negative boundary test
showing `constant_lengths` fails when `N = -1` (violating `0 < N`).
-/

open MeasureTheory Finset InformationTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open VariableSFS
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open Domains.Biology.PopulationGenetics.Coalescent.SFSDivergence
open WantedExt.Biology.PopulationGenetics.Coalescent.SFSDivergenceWanted

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergenceComplete

private lemma admissible_const_test {N : ℝ} (hN : 0 < N) : Admissible (fun _ => N) := by
  refine ⟨fun _ _ => hN, fun _ _ => intervalIntegrable_const, ?_⟩
  have hcum : ∀ t : ℝ, cumRate (fun _ => N) t = t / N := fun t => by
    simp [cumRate, div_eq_mul_inv]
  simp_rw [hcum, show ∀ t : ℝ, -(t / N) = (-N⁻¹) * t by intro t; ring]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hN)) 0

/-- Positive nonzero test for `firstCoalMean_eq_density` at constant size `N = 2`, `m = 2`. -/
example :
    (∫ t in Set.Ioi (0 : ℝ), t * ((2 : ℕ).choose 2 / (2 : ℝ)) *
      Real.exp (-((2 : ℕ).choose 2 : ℝ) * cumRate (fun _ => (2 : ℝ)) t)) = 2 := by
  rw [← firstCoalMean_eq_density (admissible_const_test (by norm_num : (0 : ℝ) < 2)) le_rfl]
  rw [firstCoalMean_eq_integral]
  have hcum : ∀ t : ℝ, cumRate (fun _ => (2 : ℝ)) t = t / 2 := fun t => by
    simp [cumRate, div_eq_mul_inv]
  simp_rw [hcum, Nat.choose_self, Nat.cast_one,
    show ∀ t : ℝ, -(1 : ℝ) * (t / 2) = (-(1 / 2 : ℝ)) * t by intro t; ring]
  rw [integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
  norm_num

/-- Positive nonzero tests for `classLength_representation` and `constant_lengths` (`N=2, n=3`). -/
example :
    classLength (fun _ => (2 : ℝ)) 3 1 = 4 ∧
    classLength (fun _ => (2 : ℝ)) 3 2 = 2 ∧
    totalLength (fun _ => (2 : ℝ)) 3 = 6 ∧
    totalLength (fun _ => (2 : ℝ)) 3 =
      pairSum 3 (firstCoalMean (fun _ => (2 : ℝ))) (treeWeight 3) ∧
    totalLength (fun _ => (2 : ℝ)) 3 =
      ∑ k ∈ Icc 2 3, k * epochMean (fun _ => (2 : ℝ)) 3 k := by
  have hconst := constant_lengths (N := 2) (by norm_num) (n := 3) (by decide)
  have hrep := classLength_representation (admissible_const_test (by norm_num : (0 : ℝ) < 2))
    (n := 3) (by decide)
  have h1 := hconst.1 ⟨0, by decide⟩
  have h2 := hconst.1 ⟨1, by decide⟩
  have hA1 : tajimaA1 3 = 3 / 2 := by
    unfold tajimaA1
    rw [show Ico 1 3 = {1, 2} by decide]
    norm_num
  refine ⟨?_, ?_, ?_, hrep.2.1, hrep.2.2⟩
  · norm_num at h1; exact h1
  · norm_num at h2; exact h2
  · rw [hconst.2, hA1]; norm_num

/-- Positive nonzero test for `klDiv_siteLaw_le_relativeLength` with `η = 1`, `ζ = 2` on `(0,∞)`. -/
example :
    siteDivergence (fun _ => (1 : ℝ)) (Function.update (fun _ => (2 : ℝ)) 0 1) 3 ≤
      (relativeFirstWaitLength (fun _ => (1 : ℝ)) (Function.update (fun _ => (2 : ℝ)) 0 1) 3 :
        EReal) := by
  have hη := admissible_const_test (by norm_num : (0 : ℝ) < 1)
  have hζ2 := admissible_const_test (by norm_num : (0 : ℝ) < 2)
  have hζ : Admissible (Function.update (fun _ => (2 : ℝ)) 0 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t _
      by_cases ht : t = 0
      · subst ht; simp
      · simp [Function.update_of_ne ht]
    · intro t ht
      refine (hζ2.localRate t ht).congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne.filter_mono ae_restrict_le] with s hs
      simp [Function.update_of_ne hs]
    · have hcum : ∀ t, cumRate (Function.update (fun _ => (2 : ℝ)) 0 1) t =
          cumRate (fun _ => (2 : ℝ)) t := by
        intro t; unfold cumRate
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with s hs _
        simp [Function.update_of_ne hs]
      simp_rw [hcum]
      exact hζ2.pairSurvival
  refine klDiv_siteLaw_le_relativeLength hη hζ (n := 3) (by decide) (cut := 0) le_rfl ?_ ?_
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; simp
  · intro t ht u hu
    simp only [Function.update_of_ne (ne_of_gt hu)]
    norm_num

/-- Concrete 2-epoch bottleneck family (`I = 1`, `J = 1`, `ε = 1`, `τ_B = 1`, `h = 2`, `δ = 1`). -/
private def sampleFamily : BottleneckFamily 1 1 where
  recent_pos := by decide
  older_pos := by decide
  start j := (j : ℝ)
  start_zero := by simp
  start_lt j _ := by push_cast; linarith
  recentSize _ := 1
  size_pos _ _ := by norm_num
  smallest _ _ := le_rfl
  height := 2
  above := by norm_num
  delta := 1
  delta_pos := by norm_num

/-- Positive nonzero tests for `bottleneck_length_bounds` and `klDiv_siteLaw_bottleneck_le`. -/
example :
    totalLength (sampleFamily.history (fun _ => true)).sizeFn 2 -
        totalLength (sampleFamily.history (fun _ => false)).sizeFn 2 ≤
      Real.exp (-1) * 2 ∧
    2 ≤ totalLength (sampleFamily.history (fun _ => false)).sizeFn 2 ∧
    siteDivergence (sampleFamily.history (fun _ => false)).sizeFn
      (sampleFamily.history (fun _ => true)).sizeFn 3 ≤
      ((Real.exp (-1) : ℝ) : EReal) := by
  have heps : sampleFamily.epsilon = 1 := rfl
  have hdur : sampleFamily.duration = 1 := by
    simp [BottleneckFamily.duration, sampleFamily]
  have hA1 : tajimaA1 2 = 1 := by
    unfold tajimaA1
    rw [show Ico 1 2 = {1} by decide]
    norm_num
  have hbounds := bottleneck_length_bounds sampleFamily (fun _ => false) (fun _ => true)
    (n := 2) le_rfl
  rw [heps, hdur, hA1] at hbounds
  have htail : ∀ t ≥ sampleFamily.start 1, ∀ u ≥ sampleFamily.start 1,
      (sampleFamily.history (fun _ => false)).sizeFn t ≤
        (sampleFamily.history (fun _ => true)).sizeFn u := by
    intro t ht u hu
    have hfx := (sampleFamily.history (fun _ => false)).sizeFn_eq (j := 1) (s := t)
      (by decide) ht (by intro h; omega)
    have hfy := (sampleFamily.history (fun _ => true)).sizeFn_eq (j := 1) (s := u)
      (by decide) hu (by intro h; omega)
    rw [hfx, hfy]
    simp [BottleneckFamily.history, BottleneckFamily.jumpsThrough, sampleFamily]
  have hkl := klDiv_siteLaw_bottleneck_le sampleFamily (fun _ => false) (fun _ => true) htail
    3 (by decide)
  rw [heps, hdur] at hkl
  refine ⟨?_, ?_, ?_⟩
  · simpa [sampleFamily] using hbounds.1
  · simpa [sampleFamily] using hbounds.2
  · simpa [sampleFamily] using hkl

/-- Negative boundary test: dropping `0 < N` in `constant_lengths` (`N = -1`, `n = 2`) makes the
survival integral diverge (`= 0` by Bochner convention), so `totalLength = 0 ≠ -2 = 2N H₁`. -/
example : totalLength (fun _ => (-1 : ℝ)) 2 ≠ 2 * (-1 : ℝ) * tajimaA1 2 := by
  have hA1 : tajimaA1 2 = 1 := by
    unfold tajimaA1
    rw [show Ico 1 2 = {1} by decide]
    norm_num
  have hcum : ∀ t : ℝ, cumRate (fun _ => (-1 : ℝ)) t = -t := fun t => by
    simp [cumRate]
  have hnot_int : ¬ IntegrableOn (fun t : ℝ => Real.exp t) (Set.Ioi 0) := by
    intro hint
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) := by
      refine hint.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg zero_le_one]
      exact Real.one_le_exp (le_of_lt ht)
    rw [integrableOn_const_iff] at h1
    rcases h1 with h1 | h1
    · norm_num at h1
    · simp [Real.volume_Ioi] at h1
  have hfc : firstCoalMean (fun _ => (-1 : ℝ)) 2 = 0 := by
    rw [firstCoalMean_eq_integral]
    simp_rw [hcum, Nat.choose_self, Nat.cast_one, neg_one_mul, neg_neg]
    exact integral_undef hnot_int
  have htot : totalLength (fun _ => (-1 : ℝ)) 2 = 0 := by
    simp [totalLength, classLength_two, hfc]
  rw [htot, hA1]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.SFSDivergenceComplete
