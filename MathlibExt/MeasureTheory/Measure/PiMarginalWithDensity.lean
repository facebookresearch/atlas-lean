/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Marginals of measures with densities on finite products

Let `μ i` be σ-finite measures on measurable spaces `α i`, for `i : Fin (n + 1)`, and let `ρ` be a
measurable density with respect to the product measure `Measure.pi μ`. Deleting the coordinate
`k` (`Fin.removeNth k`) maps the measure with density `ρ` to the measure, on the product of the
other factors, whose density at `y` is `∫⁻ t, ρ (Fin.insertNth k t y) ∂μ k`: the density
integrated over the deleted coordinate (`Measure.map_removeNth_withDensity`). The proof splits
off the coordinate `k` with the measure-preserving equivalence `MeasurableEquiv.piFinSuccAbove`
and applies Tonelli's theorem.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- **Marginal of a measure with density on a finite product.** Let `μ i` be σ-finite measures on
measurable spaces `α i`, for `i : Fin (n + 1)`, let `ρ` be a measurable function from
`∀ i, α i` to `[0, ∞]` and let `k : Fin (n + 1)`. The image, under deleting the `k`-th
coordinate, of the measure with density `ρ` with respect to the product measure `∏ i, μ i` is
the measure with density `y ↦ ∫⁻ t, ρ (Fin.insertNth k t y) ∂μ k` with respect to the product
of the other factors `∏ j, μ (k.succAbove j)`. -/
theorem map_removeNth_withDensity {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (k : Fin (n + 1)) {ρ : (∀ i, α i) → ℝ≥0∞} (hρ : Measurable ρ) :
    ((Measure.pi μ).withDensity ρ).map (Fin.removeNth k) =
      (Measure.pi fun j => μ (k.succAbove j)).withDensity
        fun y => ∫⁻ t, ρ (Fin.insertNth k t y) ∂μ k := by
  set e := MeasurableEquiv.piFinSuccAbove α k
  have hrem : Measurable (Fin.removeNth k : (∀ i, α i) → ∀ j, α (k.succAbove j)) :=
    measurable_snd.comp e.measurable
  ext s hs
  have hind : Measurable ((k.removeNth ⁻¹' s).indicator ρ) := hρ.indicator (hrem hs)
  rw [Measure.map_apply hrem hs, withDensity_apply _ (hrem hs), withDensity_apply _ hs,
    ← lintegral_indicator (hrem hs), ← lintegral_indicator hs,
    ← (measurePreserving_piFinSuccAbove μ k).symm.lintegral_comp hind]
  refine (lintegral_prod_symm _ (hind.comp e.symm.measurable).aemeasurable).trans ?_
  congr 1
  funext y
  by_cases hy : y ∈ s
  · simp [e, Set.indicator, hy, Fin.removeNth_insertNth]
  · simp [e, Set.indicator, hy, Fin.removeNth_insertNth]

end MeasureTheory.Measure
