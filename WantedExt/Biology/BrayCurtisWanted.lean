/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import MathlibExt.Probability.BrayCurtis
public import MathlibExt.Probability.TotalVariationDistance

@[expose] public section

namespace WantedExt.Biology.BrayCurtisWanted

open MeasureTheory

/-- For a vector `x : ι → ℝ` on a finite type and a real `c`, the finite measure that gives each
type `i` the mass `max (x i / c) 0`. For nonnegative `x` whose total `∑ i, x i` equals a positive
`c`, these masses are the relative abundances `x i / c`; this declaration does not state that the
measure is then a probability measure. -/
noncomputable def relativeAbundance {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (x : ι → ℝ) (c : ℝ) : FiniteMeasure ι :=
  ⟨Measure.sum (fun i => (x i / c).toNNReal • Measure.dirac i), by infer_instance⟩

/-- **Bray–Curtis dissimilarity as a total variation distance.** Let `x` and `y` be nonnegative
abundance vectors on the same finite type, whose singletons are measurable, with the same
positive total `c = ∑ i, x i = ∑ i, y i`. Then the Bray–Curtis dissimilarity of `x` and `y`
equals the total variation distance between the relative-abundance measures of `x` and `y`
at scale `c`.

Sources: J. R. Bray and J. T. Curtis, "An ordination of the upland forest communities of
southern Wisconsin", Ecological Monographs 27 (1957), 325–349,
https://doi.org/10.2307/1942268; Human Microbiome Project Consortium, "Structure, function and
diversity of the healthy human microbiome", Nature 486 (2012), 207–214, Figures 1B and 3D,
https://doi.org/10.1038/nature11234. -/
public theorem_wanted brayCurtis_eq_totalVariationDist_relativeAbundance {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (c : ℝ) (hc : 0 < c)
    (hxc : (∑ i, x i) = c) (hyc : (∑ i, y i) = c) :
    MathlibExt.Probability.brayCurtis x y =
      MathlibExt.Probability.TotalVariationDistance.totalVariationDist
        (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι)

end WantedExt.Biology.BrayCurtisWanted
