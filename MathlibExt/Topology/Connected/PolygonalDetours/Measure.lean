/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Generic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Almost every bend works simultaneously
-/

public noncomputable section
open Set Module MeasureTheory
namespace Topology.PolygonalDetours

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Almost every point is a common unobstructed bend for countably many endpoints.**
In a finite-dimensional real normed space with any additive Haar measure, fix countably many
affine flats of codimension at least two and countably many points outside them. The set of
points that either lie on a flat or cannot be joined to every specified point by an unobstructed
straight segment has measure zero.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem null_bad_bends (μ : Measure E) [μ.IsAddHaarMeasure] (F : ι → AffineSubspace ℝ E)
    [Countable ι] {P : Set E} (small : P.Countable)
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) (outside : ∀ x ∈ P, ∀ i, x ∉ F i) :
    μ (bends P F)ᶜ = 0 := by
  let : Countable P := small.to_subtype
  simp only [bends, compl_inter, compl_iInter, compl_compl]
  apply measure_union_null
  · exact measure_iUnion_null fun i => μ.addHaar_affineSubspace _ (flat_proper _ (gap i))
  · apply measure_iUnion_null; intro ⟨p, i⟩
    exact measure_mono_null (shadow_subset _ (outside p p.property i))
      (μ.addHaar_affineSubspace _ (proper_span _ _ (gap i)))

end Topology.PolygonalDetours
