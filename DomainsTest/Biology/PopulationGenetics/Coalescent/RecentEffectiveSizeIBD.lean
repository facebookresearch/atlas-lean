/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
import Mathlib.Tactic.NormNum

/-!
# Tests for the recent effective size from the IBD-shared genome fraction

The threshold probability on the canonical Kingman pair (non-vacuity), the limit form of the
small-probability approximation, the shared fraction and the estimator at concrete coalescence
times, a boundary probe showing why `P(t ≤ T)` needs the law to have no atom at `T`, and the
maximum-likelihood age of a 25 cM segment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- On the canonical Kingman pair, at effective size `100` the probability of coalescence within
`10` generations is `1 - exp (-1/10)`. -/
example : (piMeasure 2).real {ω | 100 * (KingmanTimes.ofPi 2).T 2 ω ≤ 10} =
    1 - Real.exp (-(1 / 10)) := by
  rw [measureReal_le_of_hasLaw_expMeasure_inv (by norm_num)
    ((KingmanTimes.ofPi 2).hasLaw_mul_T_two (by norm_num)) (by norm_num)]
  norm_num

/-- The main statement applies to the canonical Kingman pair: its hypotheses are satisfiable. -/
example : (piMeasure 2).real {ω | 100 * (KingmanTimes.ofPi 2).T 2 ω ≤ 10} =
    1 - Real.exp (-10 / 100) :=
  (recentEffectiveSize_ibdSharedFraction.{0, 0, 0} (KingmanTimes.ofPi 2)
    (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 10)).1.2.1.trans
    (integral_inv_mul_exp_neg_div 100 10)

/-- The approximation `1 - exp (-T / N) ≈ T / N` in limit form: `N (1 - exp (-T / N)) → T`. -/
example (T : ℝ) (hT : T ≠ 0) :
    Tendsto (fun N : ℝ => N * (1 - Real.exp (-T / N))) atTop (𝓝 T) := by
  have hv : ∀ᶠ N : ℝ in atTop, T / N ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_ne_zero hT hN.ne'
  have h := ((isEquivalent_iff_tendsto_one hv).1 (isEquivalent_one_sub_exp_neg_div T)).mul_const T
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Pi.div_apply]
  field_simp

/-- Coalescence times `1, 5, 2, 7` at four sites. -/
def times : Fin 4 → Unit → ℝ := fun γ _ => ![1, 5, 2, 7] γ

/-- Two of the four sites coalesce before `T = 3`, so the shared fraction is `1 / 2`. -/
example : ibdSharedFraction univ times 3 () = 1 / 2 := by
  rw [ibdSharedFraction, Fin.sum_univ_four]
  norm_num [times, Set.indicator_apply]

/-- Two pairs with shared fractions `1 / 2` and `1 / 4` at `T = 3` (times `1, 5, 2, 7` and
`4, 5, 2, 7`) give `f̄_T = 3 / 8` and `N̂_e = 3 / (3 / 8) = 8`. -/
def pairTimes : Fin 2 → Fin 4 → Unit → ℝ := ![fun γ _ => ![1, 5, 2, 7] γ,
  fun γ _ => ![4, 5, 2, 7] γ]

example : meanIBDSharedFraction univ univ pairTimes 3 () = 3 / 8 := by
  rw [meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction, ibdSharedFraction,
    Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

example : recentEffectiveSizeEstimate univ univ pairTimes 3 () = 8 := by
  rw [recentEffectiveSizeEstimate, meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction,
    ibdSharedFraction, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

/-- Junk value: when no site of any pair coalesces before `T`, `f̄_T = 0` and Lean's convention
`x / 0 = 0` makes the estimate `0`. -/
example : recentEffectiveSizeEstimate univ univ pairTimes 1 () = 0 := by
  rw [recentEffectiveSizeEstimate, meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction,
    ibdSharedFraction, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

/-- With exponential coalescence times of mean `N`, the shared fraction is unbiased for
`1 - exp (-T / N)` (here on the probability space `(ℝ, Exp(1/2))`, one site per coordinate). -/
example : (expMeasure 2⁻¹)[ibdSharedFraction (univ : Finset (Fin 3)) (fun _ x => x) 1] =
    1 - Real.exp (-1 / 2) := by
  have : IsProbabilityMeasure (expMeasure (2 : ℝ)⁻¹) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  exact integral_ibdSharedFraction_of_hasLaw_expMeasure_inv univ_nonempty (by norm_num)
    (fun _ _ => HasLaw.id) (by norm_num)

/-- Boundary probe: if every coalescence time equals the threshold `T` exactly (a law with an atom
at `T`), no site counts, so `E[f_T] = P(t < T) = 0` while `P(t ≤ T) = 1`. The identity
`E[f_T] = P(t ≤ T)` needs the law to have no atom at `T`. -/
example (T : ℝ) :
    (Measure.dirac (0 : ℝ))[ibdSharedFraction (univ : Finset (Fin 3)) (fun _ _ => T) T] =
      (Measure.dirac T).real (Set.Iio T) ∧
    (Measure.dirac T).real (Set.Iio T) = 0 ∧ (Measure.dirac T).real (Set.Iic T) = 1 := by
  refine ⟨integral_ibdSharedFraction univ_nonempty
    (fun _ _ => hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ => rfl)) T, ?_, ?_⟩
  · simp [measureReal_def]
  · simp [measureReal_def]

/-- A segment of `25` cM (`l = 1/4` Morgan) has maximum-likelihood age `ĝ = 1 / (2 l) = 2`
generations. -/
example : ((2 : ℝ) * (1 / 4))⁻¹ = 2 := by norm_num

example (g : ℝ) : ibdSegmentAgeLikelihood (1 / 4) g ≤ ibdSegmentAgeLikelihood (1 / 4) 2 := by
  have h := ibdSegmentAgeLikelihood_le (l := 1 / 4) (by norm_num) g
  rwa [show ((2 : ℝ) * (1 / 4))⁻¹ = 2 by norm_num] at h

/-- One generation is strictly less likely than two for that segment. -/
example : ibdSegmentAgeLikelihood (1 / 4) 1 < ibdSegmentAgeLikelihood (1 / 4) 2 := by
  have h2 : ((2 : ℝ) * (1 / 4))⁻¹ = 2 := by norm_num
  have hle := ibdSegmentAgeLikelihood_le (l := 1 / 4) (by norm_num) 1
  have hne := (ibdSegmentAgeLikelihood_eq_iff (l := 1 / 4) (g := 1) (by norm_num)).not.2
    (by norm_num)
  rw [h2] at hle hne
  exact lt_of_le_of_ne hle hne

/-- The derivative vanishes at the maximiser: `L'(1 / (2 l)) = 0`. -/
example : HasDerivAt (ibdSegmentAgeLikelihood (1 / 4)) 0 2 := by
  convert hasDerivAt_ibdSegmentAgeLikelihood (1 / 4) 2 using 1
  norm_num

/-- The likelihood is the exponential density with rate `2 g` at the segment length. -/
example : ibdSegmentAgeLikelihood (1 / 4) 2 = exponentialPDFReal 4 (1 / 4) := by
  rw [ibdSegmentAgeLikelihood_eq_exponentialPDFReal (by norm_num)]
  norm_num

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
