/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import MathlibExt.Probability.TotalVariationDistance

@[expose] public section

namespace WantedExt.Biology.BrayCurtisWanted

open MeasureTheory
open scoped BigOperators

/-- The Bray–Curtis quotient; the ecological definition requires positive combined total. -/
noncomputable def brayCurtis {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  (∑ i, |x i - y i|) / (∑ i, (x i + y i))

/-- The measure assigning mass `x i / c` to each type, for nonnegative `x` and positive `c`.
It is a probability measure when the total abundance is `c`. -/
noncomputable def relativeAbundance {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (x : ι → ℝ) (c : ℝ) : FiniteMeasure ι :=
  ⟨Measure.sum (fun i => (x i / c).toNNReal • Measure.dirac i), by infer_instance⟩

/-- For nonnegative abundance vectors on the same finite type, with positive combined total,
Bray–Curtis is the quotient of the absolute differences by the combined total, equivalently
one minus twice the shared abundance divided by that total. It lies in `[0, 1]`, is symmetric,
vanishes exactly for identical vectors, and equals one exactly when no type has positive
abundance in both vectors. Common positive rescaling preserves it. For equal positive totals
`c`, it is half the ℓ¹ distance between the relative abundances and their supremum total
variation distance. Measurable singletons ensure distinct types remain distinguishable in
the abundance measures. Ordinary real division gives the quotient a value at zero total,
but the positive-total hypothesis excludes that case from this statement.

Sources: J. R. Bray and J. T. Curtis, "An ordination of the upland forest communities of
southern Wisconsin", Ecological Monographs 27 (1957), 325–349,
https://doi.org/10.2307/1942268; Human Microbiome Project Consortium, "Structure, function and
diversity of the healthy human microbiome", Nature 486 (2012), 207–214, Figures 1B and 2D,
https://doi.org/10.1038/nature11234. -/
public theorem_wanted brayCurtis_properties {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : 0 < ∑ i, (x i + y i)) :
    brayCurtis x y = 1 - 2 * (∑ i, min (x i) (y i)) / (∑ i, (x i + y i)) ∧
      (0 ≤ brayCurtis x y ∧ brayCurtis x y ≤ 1) ∧
      brayCurtis x y = brayCurtis y x ∧
      (brayCurtis x y = 0 ↔ x = y) ∧
      (brayCurtis x y = 1 ↔ ∀ i, ¬ (0 < x i ∧ 0 < y i)) ∧
      (∀ a : ℝ, 0 < a →
        brayCurtis (fun i => a * x i) (fun i => a * y i) = brayCurtis x y) ∧
      (∀ c : ℝ, 0 < c → (∑ i, x i) = c → (∑ i, y i) = c →
        brayCurtis x y = (1 / 2 : ℝ) * ∑ i, |x i / c - y i / c| ∧
        brayCurtis x y =
          MathlibExt.Probability.TotalVariationDistance.totalVariationDist
            (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι))

end WantedExt.Biology.BrayCurtisWanted
