/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

/-!
# Tests for Beta-binomial dating of a last common ancestor cell

The prior `Beta(34, 1.6)` of Labidi-Galy et al. (mean `34 / 35.6 = 85/89`, about `0.955`); exact
posterior means and variances for a lesion diagnosed at age `60`; variance shrinkage with ten times
the counts; the zero-measure convention for an impossible count; pooled updating; a credible
interval through Beta quantiles; the binomial likelihood from uniform arrival times; concentration
along `n_k = 2 i`, `n_j = i`; and the exact three-lesion posterior mean.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.CancerGenomics.BetaBinomialAncestorDating

namespace DomainsTest.Biology.CancerGenomics.BetaBinomialAncestorDating

/-- With no mutations observed the posterior is the prior `Beta(34, 1.6)`, centred at
`34 / 35.6 = 85/89`, between `0.95` and `0.96`. -/
example : ratioPosterior 34 1.6 0 0 = betaMeasure 34 1.6 ∧
    ∫ r, r ∂ratioPosterior 34 1.6 0 0 = 85 / 89 ∧ (0.95 : ℝ) < 85 / 89 ∧ (85 / 89 : ℝ) < 0.96 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [ratioPosterior_eq (by norm_num) (by norm_num) le_rfl]
    norm_num
  · rw [integral_ratioPosterior (by norm_num) (by norm_num) le_rfl]
    norm_num

/-- The evidence of one shared mutation out of one is the prior mean `34 / 35.6 = 85/89`. -/
example : (jointLaw 34 1.6 1).snd {1} = ENNReal.ofReal (85 / 89) := by
  rw [jointLaw_snd_singleton (by norm_num) (by norm_num)]
  congr 1
  simp [betaBinomialPMF]
  norm_num

/-- `40` of `50` mutations shared, diagnosis at `60`: the posterior is `Beta(74, 11.6)`, with mean
`60 · 74 / 85.6 = 5550/107` and variance `3600 · 74 · 11.6 / (85.6² · 86.6) = 24142500/4957417`. -/
example : ratioPosterior 34 1.6 50 40 = betaMeasure 74 11.6 ∧
    ∫ x, x ∂agePosterior 60 34 1.6 50 40 = 5550 / 107 ∧
    variance id (agePosterior 60 34 1.6 50 40) = 24142500 / 4957417 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ratioPosterior_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_agePosterior (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [variance_agePosterior (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Ten times the counts at the same shared fraction shrink the posterior variance. -/
example : variance id (agePosterior 60 34 1.6 500 400) <
    variance id (agePosterior 60 34 1.6 50 40) := by
  rw [variance_agePosterior (by norm_num) (by norm_num) (by norm_num),
    variance_agePosterior (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- More shared than founder mutations is impossible: the posterior is the zero measure. -/
example : ratioPosterior 34 1.6 2 3 = 0 := ratioPosterior_of_lt 34 1.6 (by norm_num)

/-- Updating by `2` of `3` and then `4` of `5` equals updating by the pooled `6` of `8`. -/
example : ratioPosterior (34 + ((2 : ℕ) : ℝ)) (1.6 + ((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) 5 4 =
    ratioPosterior 34 1.6 (3 + 5) (2 + 4) :=
  ratioPosterior_update (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A birth age between `30` and `60` has the `Beta(74, 11.6)` probability of `[1/2, 1]`. -/
example : agePosterior 60 34 1.6 50 40 (Icc 30 60) = betaMeasure 74 11.6 (Icc (1 / 2) 1) := by
  rw [agePosterior_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Two arrival times uniform on `[0, 2]`: exactly one predates `t_j = 1` with probability
`2 · (1/2) · (1/2) = 1/2`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Fin 2 → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P)
    (hunif : ∀ i, pdf.IsUniform (U i) (Icc 0 2) P) :
    P.real {ω | {i | U i ω < 1}.ncard = 1} = 1 / 2 := by
  have h := hasLaw_ncard_lt_binomial (tj := 1) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 2) hU hind hunif
  rw [h.measureReal_eq (p := fun k => k = 1) (measurableSet_singleton 1),
    show {k : ℕ | k = 1} = {1} from rfl, binomial_real_singleton]
  norm_num

private lemma tendsto_two_mul : Tendsto (fun i : ℕ => 2 * i) atTop atTop :=
  tendsto_atTop_mono (fun i : ℕ => (by omega : i ≤ 2 * i)) tendsto_id

private lemma tendsto_half :
    Tendsto (fun i : ℕ => ((i : ℕ) : ℝ) / ((2 * i : ℕ) : ℝ)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have : (i : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Half of the founder mutations shared, `n_k = 2 i → ∞`, diagnosis at `60`: the posterior mean
tends to `30`, and the probability of missing `30` by at least `1` tends to `0`. -/
example : Tendsto (fun i : ℕ => ∫ x, x ∂agePosterior 60 34 1.6 (2 * i) i) atTop
      (𝓝 (1 / 2 * 60)) ∧
    Tendsto (fun i : ℕ => agePosterior 60 34 1.6 (2 * i) i {x | 1 ≤ |x - 1 / 2 * 60|}) atTop
      (𝓝 0) :=
  ⟨tendsto_integral_agePosterior (by norm_num) (by norm_num) 60 (1 / 2) (fun i => by omega)
      tendsto_two_mul tendsto_half,
    tendsto_agePosterior_le_abs_sub (by norm_num) (by norm_num) 60 (1 / 2) (fun i => by omega)
      tendsto_two_mul tendsto_half one_pos⟩

/-- Three lesions with the same prior, `30 ≤ 40 ≤ 45` mutations and the last diagnosis at `70`:
`E[t_j] = 70 · (64 / 75.6) · (74 / 80.6) = 592000/10881`. -/
example : ∫ x, x ∂chainAgePosterior 70 34 1.6 34 1.6 30 40 45 = 592000 / 10881 := by
  rw [integral_chainAgePosterior (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

/-- The three-lesion mean is not the two-lesion mean at the last diagnosis age with the pooled
counts: `592000/10881 ≠ 70 · 64 / 81.2`. -/
example : ∫ x, x ∂chainAgePosterior 70 34 1.6 34 1.6 30 40 45 ≠
    ∫ x, x ∂agePosterior 70 34 1.6 45 30 := by
  rw [integral_chainAgePosterior (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), integral_agePosterior (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.CancerGenomics.BetaBinomialAncestorDating
