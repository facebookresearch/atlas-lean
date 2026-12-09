/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import WantedExt.Physics.MeanAbsorbedDoseWanted

/-! # Equivalent dose in a tissue -/

open scoped BigOperators
open MeasureTheory

namespace WantedExt.Physics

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
public def_wanted equivalentDose {X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass]
    (T : Set X) (hT : MeasurableSet T) (hmT : 0 < mass.real T)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (energy : ι → SignedMeasure X) :
    { H_T : ℝ //
      H_T = ∑ R ∈ s, w R * meanAbsorbedDose ((energy R) T) (mass.real T) }

end WantedExt.Physics
