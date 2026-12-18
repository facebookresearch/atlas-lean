/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.BiomedicalImaging.EquivalentDose

/-!
# Effective dose in radiological protection

## i. Overview

For a fixed exposure, first average the equivalent doses of the two reference models within
one tissue. Then sum those averages with the prescribed tissue weights.

## ii. Key results

- `WantedExt.Physics.effectiveDose` returns the dose in sieverts together with its defining
  equality.

## iii. Table of contents

- A. Effective dose for a reference person

## iv. References

- [ICRP, *Use of Dose Quantities in Radiological Protection*, Publication 147
  (Executive Summary (a)–(c), (f)–(g); Key Points)][icrp2021dose].
-/

@[expose] public section

open MeasureTheory

namespace WantedExt.Physics

/-! ## A. Effective dose for a reference person -/

/-- **Effective dose for a reference person.** Fix an age and an exposure scenario. In the
male and female reference models, use finite mass measures in kilograms and represent each
specified tissue `T` by a measurable region of positive mass in each model. For each radiation
category in the finite set `radiations`, supply the signed measures of mean energy imparted
in joules in the two models. Use the same prescribed radiation weights `wR` for both.

Compute the two equivalent doses in sieverts for each tissue and take their arithmetic mean
$H_T = (H_T^M + H_T^F)/2$ for the sex-averaged reference person. With `ι` indexing exactly
the specified tissues and `wT` their prescribed dimensionless weights, the effective dose in
sieverts is $E = \sum_T w_T H_T$. The sum uses the weights without renormalising them.

This single value serves protection comparisons. It is not a breakdown by organ or an
assessment of an individual's risk. Such an assessment calls for organ doses and information
such as age at exposure.

Source: [ICRP, *Use of Dose Quantities in Radiological Protection*, Publication 147
(Executive Summary (a)–(c), (f)–(g); Key Points)][icrp2021dose]. Paragraph (c) specifies
sex averaging and the two models; the arithmetic mean above makes that convention explicit
here. The measure inputs follow the library's single-tissue dose calculation. -/
noncomputable def effectiveDose {ι ρ M F : Type*} [Fintype ι]
    [MeasurableSpace M] [MeasurableSpace F]
    (massM : Measure M) [IsFiniteMeasure massM] (massF : Measure F) [IsFiniteMeasure massF]
    (regionM : ι → Set M) (regionF : ι → Set F)
    (hM : ∀ T, MeasurableSet (regionM T)) (hF : ∀ T, MeasurableSet (regionF T))
    (hmM : ∀ T, 0 < massM.real (regionM T)) (hmF : ∀ T, 0 < massF.real (regionF T))
    (radiations : Finset ρ) (wR : ρ → ℝ)
    (energyM : ρ → SignedMeasure M) (energyF : ρ → SignedMeasure F) (wT : ι → ℝ) :
    { E : ℝ //
      let H := fun T =>
        ((equivalentDose massM (regionM T) (hM T) (hmM T) radiations wR energyM).val +
          (equivalentDose massF (regionF T) (hF T) (hmF T) radiations wR energyF).val) / 2
      E = ∑ T, wT T * H T } :=
  ⟨_, rfl⟩

end WantedExt.Physics
