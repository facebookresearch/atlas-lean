/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Measurable families of infinite product measures

`Measure.infinitePi μ` is the product of a family `(μ i)` of probability measures. When each
factor `μ a i` depends measurably on a parameter `a`, for the Giry σ-algebra on measures, so does
the product: the square cylinders form a π-system that generates the product σ-algebra, and the
product measure of a square cylinder is the finite product of the masses its factors give to its
sides. So a family of Markov kernels gives a Markov kernel into the infinite product, with
independent coordinates.

## Main results

* `MeasureTheory.Measure.measurable_infinitePi`.
-/

@[expose] public section

open MeasureTheory

/-- The infinite product of a family of probability measures depends measurably on a parameter
`a` (for the Giry σ-algebras) when each factor `μ a i` does. -/
theorem MeasureTheory.Measure.measurable_infinitePi {α ι : Type*} [MeasurableSpace α]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : α → (i : ι) → Measure (X i)}
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a ↦ μ a i) :
    Measurable fun a ↦ Measure.infinitePi (μ a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ MeasurableSet.univ) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at ht
  simp_rw [Measure.infinitePi_pi _ fun i _ ↦ ht i]
  exact Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_coe (ht i)).comp (hμ i)
