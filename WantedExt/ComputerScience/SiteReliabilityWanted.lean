/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Empirical reliability at sites and in pooled encounter tables -/

@[expose] public section

namespace Cslib.MachineLearning.SiteReliability

/-- Encounter indices distinguish repeated observations with identical recorded values. -/
structure EncounterTable (ι G : Type*) where
  encounters : Finset ι
  site : ι → G
  forecast : ι → ℝ
  outcome : ι → Bool
  forecast_mem : ∀ i ∈ encounters, forecast i ∈ Set.Icc (0 : ℝ) 1

/-- `some g` restricts to site `g`; `none` pools encounters across sites. -/
noncomputable def population {ι G : Type*} (T : EncounterTable ι G)
    (g : Option G) (B : Set ℝ) : Finset ι := by
  classical
  exact T.encounters.filter fun i =>
    (match g with | none => True | some g => T.site i = g) ∧ T.forecast i ∈ B

/-- Sum of binary outcomes over the indicated encounter indices. -/
def eventSum {ι G : Type*} (T : EncounterTable ι G) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, if T.outcome i then (1 : ℝ) else 0

/-- Only labels occurring in the table enter the finite pooled sums. -/
noncomputable def attainedSites {ι G : Type*} (T : EncounterTable ι G) : Finset G := by
  classical
  exact T.encounters.image T.site

/-- Data and laws for empirical reliability, calibration, and reliability-diagram bins. -/
structure EmpiricalReliability {ι G : Type*} (T : EncounterTable ι G) where
  profile : Option G → ℝ → Option ℝ
  calibrated : Option G → Prop
  binPoint : Option G → Set ℝ → Option (ℝ × ℝ)
  binCalibrated : Option G → Set ℝ → Prop
  profile_none : ∀ (g : Option G) (s : ℝ),
    profile g s = none ↔ (population T g {s}).card = 0
  profile_value : ∀ (g : Option G) (s v : ℝ),
    profile g s = some v ↔
      0 < (population T g {s}).card ∧
        v = eventSum T (population T g {s}) / ((population T g {s}).card : ℝ)
  calibration : ∀ (g : Option G),
    calibrated g ↔ ∀ (s : ℝ),
      0 < (population T g {s}).card → profile g s = some s
  pooled_value : ∀ (s : ℝ),
    0 < (population T none {s}).card →
      profile none s = some
        ((∑ g ∈ attainedSites T, eventSum T (population T (some g) {s})) /
          (∑ g ∈ attainedSites T, ((population T (some g) {s}).card : ℝ)))
  bin_none : ∀ (g : Option G) (B : Set ℝ),
    binPoint g B = none ↔ (population T g B).card = 0
  bin_value : ∀ (g : Option G) (B : Set ℝ) (x y : ℝ),
    binPoint g B = some (x, y) ↔
      0 < (population T g B).card ∧
        x = (∑ i ∈ population T g B, T.forecast i) /
          ((population T g B).card : ℝ) ∧
        y = eventSum T (population T g B) / ((population T g B).card : ℝ)
  bin_calibration : ∀ (g : Option G) (B : Set ℝ),
    binCalibrated g B ↔ ∃ (x : ℝ), binPoint g B = some (x, x)

/-- Empirical site reliability at attained forecast values, with pooled reliability and
calibration and the mean-forecast refinement for bins. For every finite encounter table,
construct a partial profile whose domain is precisely the scores with positive encounter
count and whose values are binary event sums divided by encounter counts. Site calibration
and pooled calibration require equality with the forecast at each attained score in their
respective populations. Pooled fractions use sums of site event totals and site counts.
Bin points pair the mean forecast with the event fraction, and bin calibration compares
these two values. No sampling law or independence assumption is imposed; indices preserve
repeated encounters, and the site-label type need not be finite.

Source: J. Vaicenavicius et al., "Evaluating model calibration in classification", AISTATS
(2019), §3.1 and §4.4, "Classical reliability diagrams". The table uses the uniform empirical
law, restricted to the indicated site or pooled without restriction.
https://proceedings.mlr.press/v89/vaicenavicius19a/vaicenavicius19a.pdf -/
def_wanted empirical_site_reliability {ι G : Type*} (T : EncounterTable ι G) :
    EmpiricalReliability T

end Cslib.MachineLearning.SiteReliability
