/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.Superspreading
import Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.NatFloor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Size-biased negative-binomial offspring and the 80% transmission share

The size-biased atoms and cumulative transmission share follow from the existing
negative-binomial identity. Normalization and the first moment give the population
and transmission tails for positive mean and dispersion.

Sources: A. Endo, CMMID COVID-19 Working Group, S. Abbott, A. J. Kucharski and S. Funk,
"Estimating the overdispersion in COVID-19 transmission using outbreak sizes outside China",
Wellcome Open Research (2020), Methods: "Model" and "Proportion responsible for 80% of
secondary transmissions", https://doi.org/10.12688/wellcomeopenres.15842.3;
J. O. Lloyd-Smith, S. J. Schreiber, P. E. Kopp and W. M. Getz, "Superspreading and the effect
of individual variation on disease emergence", Nature (2005),
https://doi.org/10.1038/nature04153.
-/

@[expose] public section

namespace WantedExt.Biology.SizeBiasedNegativeBinomialWanted

open MeasureTheory
open MathlibExt.Biology.Epidemiology.Superspreading

private lemma integral_natFloor_of_hasSum (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (S : ℝ) (hs : HasSum f S) :
    IntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), f ⌊x⌋₊) = S := by
  have hlim : Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..n, f ⌊x⌋₊)
      Filter.atTop (nhds S) := by
    simpa only [intervalIntegral.integral_comp_natFloor_eq_sum] using hs.tendsto_sum_nat
  have hi : IntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Set.Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto S 0
      (fun n : ℕ => (intervalIntegrable_comp_natFloor f 0 n).1)
      tendsto_natCast_atTop_atTop
      (by simpa only [Real.norm_of_nonneg (hf _)] using hlim)
  exact ⟨hi, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop) hlim⟩

/-- Fraction of infected individuals above the real threshold `X`, with the offspring law
interpolated constantly on each interval `[n, n + 1)`. -/
noncomputable def populationTail (R k X : ℝ) : ℝ :=
  ∫ x in Set.Ioi X, nbPmf R k ⌊x⌋₊

/-- Size biasing the negative-binomial offspring law of positive mean `R` and dispersion `k`
gives `1 + Y`, where `Y` has dispersion `k + 1` and the same success probability
`q = k / (k + R)`. In the mean/dispersion parameterization of `nbPmf`, the mean of `Y` is
`R * (k + 1) / k`. The first clause specifies every atom, including zero; at `n ≥ 1` it is
the identity `(n / R) * NB(n; k, q) = NB(n - 1; k + 1, q)`.

For each real `X > 1`, the cumulative transmission share equals the shifted law's
piecewise-constant cumulative probability at `X - 1`. If this share is `1 - 4 / 5`,
the fraction `p₈₀ = populationTail R k X` lies in `[0, 1]`, satisfies
`1 - p₈₀ = ∫₀ˣ NB(⌊x⌋; k, q) dx`, and accounts for `4 / 5` of transmission.
Real thresholds retain fractional selection within a class of equal offspring counts.

Sources: A. Endo, CMMID COVID-19 Working Group, S. Abbott, A. J. Kucharski and S. Funk,
"Estimating the overdispersion in COVID-19 transmission using outbreak sizes outside China",
Wellcome Open Research (2020), Methods: "Model" and "Proportion responsible for 80% of
secondary transmissions", https://doi.org/10.12688/wellcomeopenres.15842.3;
J. O. Lloyd-Smith, S. J. Schreiber, P. E. Kopp and W. M. Getz, "Superspreading and the effect
of individual variation on disease emergence", Nature (2005),
https://doi.org/10.1038/nature04153. -/
public theorem nbPmf_sizeBias_transmissionShare (R k : ℝ) (hR : 0 < R) (hk : 0 < k) :
    (∀ n : ℕ, (n : ℝ) / R * nbPmf R k n =
      if n = 0 then 0 else nbPmf (R * (k + 1) / k) (k + 1) (n - 1)) ∧
    (∀ X : ℝ, 1 < X →
      (1 / R) * (∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊) =
        ∫ x in (0 : ℝ)..(X - 1), nbPmf (R * (k + 1) / k) (k + 1) ⌊x⌋₊) ∧
    (∀ X : ℝ, 1 < X →
      (1 / R) * (∫ x in (0 : ℝ)..X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊) =
        1 - (4 / 5 : ℝ) →
      populationTail R k X ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - populationTail R k X = (∫ x in (0 : ℝ)..X, nbPmf R k ⌊x⌋₊) ∧
      (1 / R) * (∫ x in Set.Ioi X, (⌊x⌋₊ : ℝ) * nbPmf R k ⌊x⌋₊) = (4 / 5 : ℝ))
    := by
  obtain ⟨hatom, -, hcumulative, -, -⟩ :=
    Domains.Biology.Epidemiology.SizeBiasedNegativeBinomial.sizeBiased_nbPmf_and_transmissionShare
      hR hk
  have hmean : (k + 1) * R / k = R * (k + 1) / k := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · simpa [hn, hmean] using hatom n (Nat.one_le_iff_ne_zero.mpr hn)
  · intro X hX
    simpa only [hmean] using hcumulative X hX.le
  · intro X hX hshare
    have hnonneg : ∀ n, 0 ≤ nbPmf R k n := nbPmf_nonneg hk hR.le
    obtain ⟨hp, hptotal⟩ := integral_natFloor_of_hasSum (nbPmf R k) hnonneg 1
      (by simpa only [funext (nbPmf_eq_negBinomialReal R k)] using
        ProbabilityTheory.hasSum_negBinomialReal hk hR.le)
    obtain ⟨hw, hwtotal⟩ := integral_natFloor_of_hasSum
      (fun n => (n : ℝ) * nbPmf R k n)
      (fun n => mul_nonneg (Nat.cast_nonneg n) (hnonneg n)) R
      (by simpa only [nbPmf_eq_negBinomialReal] using
        ProbabilityTheory.hasSum_mul_negBinomialReal hk hR.le)
    have hX0 : 0 ≤ X := by linarith
    have hpadd := intervalIntegral.integral_interval_add_Ioi hp
      (hp.mono_set (Set.Ioi_subset_Ioi hX0))
    have hwadd := intervalIntegral.integral_interval_add_Ioi hw
      (hw.mono_set (Set.Ioi_subset_Ioi hX0))
    rw [hptotal] at hpadd
    rw [hwtotal] at hwadd
    have htail : 0 ≤ populationTail R k X :=
      integral_nonneg (fun x => hnonneg ⌊x⌋₊)
    have hhead : 0 ≤ ∫ x in (0 : ℝ)..X, nbPmf R k ⌊x⌋₊ :=
      intervalIntegral.integral_nonneg hX0 (fun x _ => hnonneg ⌊x⌋₊)
    change (∫ x in (0 : ℝ)..X, nbPmf R k ⌊x⌋₊) + populationTail R k X = 1 at hpadd
    refine ⟨⟨htail, by linarith⟩, by linarith, ?_⟩
    have hnormalized := congrArg (fun y : ℝ => (1 / R) * y) hwadd
    rw [mul_add, one_div_mul_cancel hR.ne'] at hnormalized
    linarith

end WantedExt.Biology.SizeBiasedNegativeBinomialWanted
