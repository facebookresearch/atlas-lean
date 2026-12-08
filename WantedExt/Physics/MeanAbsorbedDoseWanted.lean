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

/-! # Mean absorbed dose in a tissue -/

open scoped BigOperators
open MeasureTheory

namespace WantedExt.Physics

/-- Mean energy imparted by ionizing radiation over a stated exposure divided by mass.
Energy is expressed in joules, mass in kilograms, and mean absorbed dose in grays:
one gray is one joule per kilogram. The physical definition applies to positive mass. -/
public noncomputable def meanAbsorbedDose (ε m : ℝ) : ℝ := ε / m

/-- Let `T` be a measurable tissue or material region with positive mass. Model mass by the
finite measure `mass` and mean energy imparted by ionizing radiation over the stated exposure
by the signed measure `energy`. Thus the whole-region quantities are `mass.real T` kilograms
and `energy T` joules, and its mean absorbed dose is `meanAbsorbedDose (energy T) (mass.real T)`.

For every finite disjoint partition `part` covering `T`, with measurable parts of positive
mass, the part masses and mean imparted energies add to those of `T`. Consequently the
whole-region dose is the mass-weighted average of the part doses, in both normalized forms.
Measurability and finiteness make these set-function quantities well-defined as real numbers.
Positive whole-region mass excludes an empty partition. This is a regional mean; it does not
assert equality with the dose at any specified point.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§3.2.3, equation (3.1), and §1.1.10, Table 1.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
public theorem_wanted mean_absorbed_dose {X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass] (energy : SignedMeasure X)
    (T : Set X) (hT : MeasurableSet T) (hmT : 0 < mass.real T) :
    ∀ (ι : Type*) (s : Finset ι) (part : ι → Set X)
      (hmeasurable : ∀ i ∈ s, MeasurableSet (part i))
      (hdisjoint : (s : Set ι).PairwiseDisjoint part)
      (hcover : (⋃ i ∈ s, part i) = T)
      (hpositive : ∀ i ∈ s, 0 < mass.real (part i)),
      (∑ i ∈ s, mass.real (part i)) = mass.real T ∧
      (∑ i ∈ s, energy (part i)) = energy T ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        (∑ i ∈ s, mass.real (part i) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))) /
          (∑ i ∈ s, mass.real (part i)) ∧
      meanAbsorbedDose (energy T) (mass.real T) =
        ∑ i ∈ s, (mass.real (part i) / mass.real T) *
          meanAbsorbedDose (energy (part i)) (mass.real (part i))

end WantedExt.Physics
