/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-! # Size-biased negative-binomial offspring and the 80% transmission share -/

@[expose] public section

namespace WantedExt.Biology.SizeBiasedNegativeBinomialWanted

open MeasureTheory
open MathlibExt.Biology.Epidemiology.Superspreading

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
public theorem_wanted nbPmf_sizeBias_transmissionShare (R k : ℝ) (hR : 0 < R) (hk : 0 < k) :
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

end WantedExt.Biology.SizeBiasedNegativeBinomialWanted
