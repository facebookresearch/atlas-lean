/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # The lake's area at depth -/

@[expose] public section

namespace WantedExt.EarthScience.LakeAreaAtDepthWanted

open MeasureTheory

/-- The hypsographic area of a lake at nonnegative depth `z` is the absolute horizontal
area of the locations in its footprint whose bed depth is at least `z`.

Planar coordinates, elevations and depths are in metres, so planar Lebesgue measure gives
area in square metres, without normalization by the surface area. The surface elevation
`surface` is fixed. Water over each location `x` in `footprint` occupies exactly the closed
interval from `surface - depth x` to `surface`, excluding submerged overhangs and cavities.
The footprint is measurable with finite area, and depth is measurable, bounded and
nonnegative on the footprint. The two defining equalities identify horizontal water-slice
area with depth-superlevel area. The inclusive threshold retains a flat bed at its exact
depth; no zero-area condition is imposed at maximum depth.

Sources: Rounds, Vitense and Hansen, "Digitizing lake bathymetric data using
ImageJ" (2023), Figure 1A–B and Discussion, https://doi.org/10.1002/lom3.10569;
OpenStax, Calculus, volume 2, §2.2, "Volume and the Slicing Method",
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing. -/
def_wanted hypsographic_area (surface : ℝ) (footprint : Set (ℝ × ℝ))
    (hfootprint : MeasurableSet footprint) (hfinite : volume footprint < ⊤)
    (depth : (ℝ × ℝ) → ℝ) (hmeasurable : Measurable fun x : footprint => depth x)
    (hbounded : BddAbove (depth '' footprint)) (hnonneg : ∀ x ∈ footprint, 0 ≤ depth x) :
    {A : NNReal → ℝ // ∀ z : NNReal,
      A z = volume.real {x | x ∈ footprint ∧
        surface - (z : ℝ) ∈ Set.Icc (surface - depth x) surface} ∧
      A z = volume.real {x | x ∈ footprint ∧ (z : ℝ) ≤ depth x}}

end WantedExt.EarthScience.LakeAreaAtDepthWanted
