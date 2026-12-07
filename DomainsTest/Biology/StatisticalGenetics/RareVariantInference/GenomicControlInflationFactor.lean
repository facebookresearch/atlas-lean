/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControlInflationFactor

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics
  MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
  Domains.Biology.StatisticalGenetics.GenomicControlInflationFactor

namespace DomainsTest.Biology.StatisticalGenetics.GenomicControlInflationFactor

/-- One marker, whose score is the identity on `ℝ` under `𝒩(0, 2)`: `λ = 2`. -/
noncomputable def G2 : CommonInflationModel (gaussianReal 0 2) Unit where
  lam := 2
  lam_ne_zero := two_ne_zero
  score := fun _ => id
  hasLaw_score := fun _ => HasLaw.id

/-- With one null marker the estimate is its statistic divided by `m₁ = (Φ⁻¹(3/4))²`. -/
example (x : ℝ) :
    gcInflationFactor G2 0 {()} x = x ^ 2 / cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 := by
  simp [gcInflationFactor_eq_medianRatio, medianRatio, Multiset.midpointMedian_eq_sorted, G2]

/-- A signal enters through the z-score: the statistic is `(Z + μ)²`. -/
example (x : ℝ) :
    gcInflationFactor G2 (fun _ _ => 1) {()} x =
      (x + 1) ^ 2 / cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 := by
  simp [gcInflationFactor_eq_medianRatio, medianRatio, Multiset.midpointMedian_eq_sorted, G2]

/-- With no markers the estimate is `0`. -/
example (x : ℝ) : gcInflationFactor G2 0 ∅ x = 0 := by
  simp [gcInflationFactor_eq_medianRatio, medianRatio, Multiset.midpointMedian_eq_sorted]

/-- With one null marker the estimate is almost surely positive. -/
example : ∀ᵐ x ∂(gaussianReal 0 2), 0 < gcInflationFactor G2 0 {()} x :=
  ae_gcInflationFactor_pos G2 ∅ (fun _ _ _ => rfl) (by simp)

/-- One marker: its corrected statistic is `m₁` whenever the estimate is nonzero. -/
example (x : ℝ) (h : gcInflationFactor G2 0 {()} x ≠ 0) :
    x ^ 2 / gcInflationFactor G2 0 {()} x = cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 := by
  have := (midpointMedian_div_gcInflationFactor G2 0 {()} x h).1
  simpa [Multiset.midpointMedian_eq_sorted, G2] using this

/-- The null law of `x²` under `𝒩(0, 2)` has median `2 m₁`, and no other. -/
example (m : ℝ) :
    IsMedian ((gaussianReal 0 2).map fun x => x ^ 2) m ↔
      m = 2 * cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 := by
  simpa [G2] using (hasLaw_sq_and_isMedian_iff G2 () m).2

/-- Scaling every statistic by `3` scales the estimate by `3`. -/
example (s : Finset ℕ) (T : ℕ → ℝ) : medianRatio s (fun k => 3 * T k) = 3 * medianRatio s T :=
  medianRatio_const_mul s T 3

/-- With one study, the inverse-variance statistic is the study's own `β² / v`. -/
example (b v : ℝ) (hv : v ≠ 0) : ivwStat ![v] ![b] = b ^ 2 / v := by
  simp [ivwStat, MetaAnalysis.inverseVarianceWeights, hv]

/-- With no associated markers (`A = ∅`) the density hypothesis holds, and the estimate of the
first `n` markers tends to `λ` almost surely. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (G : CommonInflationModel P ℕ)
    (hind : Pairwise fun i j => IndepFun (G.score i) (G.score j) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n => gcInflationFactor G 0 (Finset.range n) ω) Filter.atTop
      (nhds G.lam) :=
  ae_tendsto_gcInflationFactor G hind ∅ (fun _ _ => rfl) (by simp)

end DomainsTest.Biology.StatisticalGenetics.GenomicControlInflationFactor
