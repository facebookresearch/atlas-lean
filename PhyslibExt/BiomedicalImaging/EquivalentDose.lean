/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import MathlibExt.Physics.MeanAbsorbedDose
import Batteries.Tactic.Lint.Basic

/-!
# Equivalent dose in a tissue

The equivalent dose in one tissue: radiation-weighted sum of the tissue-mean absorbed doses.

## i. Overview

For one tissue or organ `T` of positive mass, with a finite mass measure, the mean energy imparted
by each radiation category `R` of a finite set given as a signed measure, and prescribed radiation
weighting factors `w R`, the equivalent dose is `H_T = ∑ R ∈ s, w R * D_{T,R}`, where
`D_{T,R} = meanAbsorbedDose ((energy R) T) (mass.real T)` is the tissue-mean absorbed dose of
category `R`. The definition `equivalentDose` gives this real number together with the proof
that it equals the sum.

## ii. Key results

- `WantedExt.Physics.equivalentDose`: the equivalent dose `∑ R ∈ s, w R * D_{T,R}`.

## iii. Table of contents

- A. The equivalent dose

## iv. References

- D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), *Nuclear Medicine
  Physics: A Handbook for Teachers and Students*, IAEA (2014), §3.2.3, equation (3.1) (the mean
  organ or tissue dose), and §3.2.3.1, equation (3.2) with the sum over radiation types for mixed
  exposure, pp. 77–78.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace WantedExt.Physics

/-! ## A. The equivalent dose -/

/-- For one tissue or organ `T`, modeled as a measurable region with positive mass, the
equivalent dose combines the tissue-mean absorbed doses from different radiation categories
using prescribed radiation weighting factors. Model mass by the finite measure `mass`
(kilograms) and, for each radiation category `R` in the finite set `s`, the mean energy
imparted over the stated exposure by the signed measure `energy R` (joules). Then
`meanAbsorbedDose ((energy R) T) (mass.real T)` is the contribution in gray of category `R`
to the tissue-mean absorbed dose, and with dimensionless prescribed weighting factors `w R`
the equivalent dose is `H_T = ∑ R ∈ s, w R * D_{T,R}`.

`H_T` is reported in sieverts, not grays; both units have dimension energy per mass, and the
name distinguishes the weighted protection quantity from absorbed dose. The weighting runs
over radiation categories for one fixed tissue, so this is a single-tissue quantity, not a
whole-body average. No sign or bound hypotheses are imposed on the prescribed weights, and
`s` may be empty (the empty sum is zero), since the source prescribes the factors and the
finite set of contributions without such constraints.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3.1, equation (3.2) and the mixed-radiation sum.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
@[nolint unusedArguments]
noncomputable def equivalentDose {X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass]
    (T : Set X) (hT : MeasurableSet T) (hmT : 0 < mass.real T)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (energy : ι → SignedMeasure X) :
    { H_T : ℝ //
      H_T = ∑ R ∈ s, w R * meanAbsorbedDose ((energy R) T) (mass.real T) } :=
  ⟨∑ R ∈ s, w R * meanAbsorbedDose ((energy R) T) (mass.real T), rfl⟩

end WantedExt.Physics
