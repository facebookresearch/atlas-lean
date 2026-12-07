/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.Filter.ENNReal

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.EuclideanPackingDensityWanted

/-- **Euclidean sphere-packing density.** In dimension `d`, a packing has a set of centers
in `EuclideanSpace ℝ (Fin d)` and a real separation `s > 0`, with distinct centers at distance
at least `s`. Its occupied region is the union of open balls of radius `s / 2` about the
centers. For `R > 0`, its covered fraction is the volume of the occupied region intersected
with the open ball `B(0, R)`, divided by the volume of `B(0, R)`. Its upper density is the
limsup of this fraction as the real radius tends to infinity. The value `Δ` is the supremum
of these upper densities over all packings, in `ℝ≥0∞`.

The formula extends the fraction to all real radii; nonpositive radii have empty observation
balls and give zero by `0 / 0 = 0`, without affecting the limsup. Empty center sets and
dimension zero are allowed. The subtype specifies the wanted value by its defining equality.

Source: OpenAI, `ten-proofs`, `ComparatorChallenges/A_SpherePacking.lean`, lines 58–77:
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L58-L77 -/
def_wanted euclideanPackingDensity_wanted (d : ℕ) :
    { Δ : ℝ≥0∞ //
      Δ = ⨆ (centers : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
        (_hs : 0 < s) (_hsep : centers.Pairwise (fun x y ↦ s ≤ dist x y)),
        limsup (fun R : ℝ ↦
          volume ((⋃ c ∈ centers, Metric.ball c (s / 2)) ∩ Metric.ball 0 R) /
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) atTop }

end MathlibExt.Geometry.EuclideanPackingDensityWanted
