/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.ExponentiallyScaledOdds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.ACMGAMPCombiningRulesWanted

open WantedExt.Biology.ExponentiallyScaledOddsWanted

def combiningRules : Fin 17 → Classification × (EvidenceKind → ℕ) :=
  ![(.pathogenic, evidenceCount 0 0 1 1 0 0),
    (.pathogenic, evidenceCount 0 2 0 1 0 0),
    (.pathogenic, evidenceCount 1 1 0 1 0 0),
    (.pathogenic, evidenceCount 2 0 0 1 0 0),
    (.pathogenic, evidenceCount 0 0 2 0 0 0),
    (.pathogenic, evidenceCount 0 3 1 0 0 0),
    (.pathogenic, evidenceCount 2 2 1 0 0 0),
    (.pathogenic, evidenceCount 4 1 1 0 0 0),
    (.likelyPathogenic, evidenceCount 0 1 0 1 0 0),
    (.likelyPathogenic, evidenceCount 0 1 1 0 0 0),
    (.likelyPathogenic, evidenceCount 2 0 1 0 0 0),
    (.likelyPathogenic, evidenceCount 0 3 0 0 0 0),
    (.likelyPathogenic, evidenceCount 2 2 0 0 0 0),
    (.likelyPathogenic, evidenceCount 4 1 0 0 0 0),
    (.benign, evidenceCount 0 0 0 0 0 2),
    (.likelyBenign, evidenceCount 0 0 0 0 1 1),
    (.likelyBenign, evidenceCount 0 0 0 0 2 0)]

noncomputable def combinedExponent (r : Fin 17) : ℝ :=
  let N := (combiningRules r).2
  (N .supporting : ℝ) / 8 + (N .moderate : ℝ) / 4 +
    (N .strong : ℝ) / 2 + (N .veryStrong : ℝ) -
    (N .benignSupporting : ℝ) / 8 - (N .benignStrong : ℝ) / 2

noncomputable def combinedOdds (r : Fin 17) : ℝ :=
  (350 : ℝ) ^ combinedExponent r

noncomputable def posterior (r : Fin 17) : ℝ :=
  combinedOdds r * (1 / 10) / ((combinedOdds r - 1) * (1 / 10) + 1)

noncomputable def roundThree (p : ℝ) : ℝ :=
  (⌊1000 * p + 1 / 2⌋ : ℤ) / (1000 : ℝ)

def inBand : Classification → ℝ → Prop
  | .pathogenic, p => 99 / 100 < p
  | .likelyPathogenic, p => 9 / 10 ≤ p ∧ p ≤ 99 / 100
  | .likelyBenign, p => 1 / 1000 ≤ p ∧ p < 1 / 10
  | .benign, p => p < 1 / 1000
  | .uncertainSignificance, _ => False

def consistent (r : Fin 17) : Prop :=
  inBand (combiningRules r).1 (posterior r) ∨
    ((combiningRules r).1 = .likelyPathogenic ∧
      inBand .likelyPathogenic (roundThree (posterior r)))

/-- **Bayesian consistency of the ACMG/AMP combining rules.** At exponential scale
`X = 2`, very-strong pathogenic odds `350`, and prior `0.10`, exactly two of the
seventeen modeled combinations are inconsistent: pathogenic rule (ii), two strong
items, and likely-pathogenic rule (i), one very strong and one moderate item.

The table uses the minimum evidence counts of the eight pathogenic, six likely
pathogenic, one benign, and two likely-benign combinations in that order. Indices
`0–3` are pathogenic (i)(a–d), `4` is pathogenic (ii), `5–7` are pathogenic
(iii)(a–c), `8–13` are likely pathogenic (i–vi), and `14–16` are the three benign
combinations. The eighteenth criterion, stand-alone BA1, has no index in this model.
Counts are in the prerequisite's six evidence categories; benign counts contribute
negative exponents. Combined odds and posterior are the calibrated model formulas.

Consistency uses the page's bands, including the closed lower likely-pathogenic
endpoint `0.900`. A likely-pathogenic combination is also counted as consistent
when its posterior rounded to three decimals lies in that band. Rounding means
`floor (1000 * p + 1/2) / 1000`; the five exponent-`3/4` combinations have exact
posterior below `0.900` but rounded posterior `0.900`. All decimal approximations
below are specified by explicit absolute-error bounds.

Source: S. V. Tavtigian, M. S. Greenblatt, S. M. Harrison et al.,
"Modeling the ACMG/AMP variant classification guidelines as a Bayesian
classification framework", Genetics in Medicine (2018), Results and Table 1,
https://doi.org/10.1038/gim.2017.210. -/
public theorem_wanted bayesian_consistency :
    (∀ r : Fin 17, posterior r = combinedOdds r / (combinedOdds r + 9)) ∧
    (combinedExponent 4 = 1 ∧ combinedOdds 4 = 350 ∧
      posterior 4 = 35 / 35.9 ∧ |posterior 4 - 0.975| < 0.0005 ∧
      inBand .likelyPathogenic (posterior 4) ∧
      ¬ inBand .pathogenic (posterior 4)) ∧
    (combinedExponent 8 = 5 / 4 ∧
      combinedOdds 8 = (350 : ℝ) ^ (5 / 4 : ℝ) ∧
      |combinedOdds 8 - 1514| < 0.5 ∧ |posterior 8 - 0.994| < 0.0005 ∧
      inBand .pathogenic (posterior 8) ∧
      ¬ inBand .likelyPathogenic (posterior 8)) ∧
    (∀ r : Fin 17, 9 ≤ r.val → r.val ≤ 13 →
      combinedExponent r = 3 / 4 ∧
      combinedOdds r = (350 : ℝ) ^ (3 / 4 : ℝ) ∧
      |combinedOdds r - 80.92| < 0.005 ∧
      |posterior r - 0.8999| < 0.00005 ∧ posterior r < 0.9 ∧
      roundThree (posterior r) = 0.900 ∧
      inBand .likelyPathogenic (roundThree (posterior r)) ∧ consistent r) ∧
    (combinedExponent 0 = 3 / 2 ∧
      ∀ r : Fin 17, r.val < 8 → r ≠ 4 →
        0.994 ≤ posterior r ∧ inBand .pathogenic (posterior r) ∧ consistent r) ∧
    (combinedExponent 14 = -1 ∧
      |posterior 14 - 0.00032| < 0.000005 ∧
      inBand .benign (posterior 14) ∧ consistent 14) ∧
    (combinedExponent 15 = -5 / 8 ∧
      |posterior 15 - 0.0028| < 0.00005 ∧
      inBand .likelyBenign (posterior 15) ∧ consistent 15) ∧
    (combinedExponent 16 = -1 / 4 ∧
      combinedOdds 16 = (350 : ℝ) ^ (-1 / 4 : ℝ) ∧
      |combinedOdds 16 - 0.23| < 0.005 ∧ |posterior 16 - 0.025| < 0.0005 ∧
      inBand .likelyBenign (posterior 16) ∧ consistent 16) ∧
    (∀ r : Fin 17, ¬ consistent r ↔ r = 4 ∨ r = 8)

end WantedExt.Biology.ACMGAMPCombiningRulesWanted
