/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.Volume
public import MathlibExt.MeasureTheory.Measure.HausdorffEuclidean

/-!
# The Riemannian volume of Euclidean space

The normalised Hausdorff measure `Manifold.normalizedHausdorffMeasure` is Mathlib's Euclidean
Hausdorff measure `μHE`, by the computation `μHE[d] = (ω_d / 2 ^ d) • μH[d]` of
`MathlibExt/MeasureTheory/Measure/HausdorffEuclidean.lean`. In particular it is Lebesgue measure on
every finite-dimensional real inner product space, which is also its Riemannian volume.

## Main declarations

* `Manifold.normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure`: the normalised Hausdorff
  measure is `μHE`.
* `Manifold.normalizedHausdorffMeasure_innerProductSpace`,
  `Manifold.normalizedHausdorffMeasure_euclideanSpace` and
  `Manifold.riemannianVolume_innerProductSpace`: on a finite-dimensional real inner product space,
  and on `EuclideanSpace ℝ (Fin n)`, the normalised Hausdorff measure, and so the Riemannian volume,
  is Lebesgue measure.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, Section 2.2 (where `ℋⁿ = ℒⁿ` is proved for the normalised Hausdorff measure).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Module
open scoped ENNReal Manifold

namespace Manifold

/-- The normalised Hausdorff measure `normalizedHausdorffMeasure n X` of an extended metric space
`X` is Mathlib's Euclidean Hausdorff measure `μHE[n]`. -/
theorem normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure (n : ℕ) (X : Type*)
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    normalizedHausdorffMeasure n X = μHE[n] := by
  rw [normalizedHausdorffMeasure, MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]

/-- On a real inner product space `V` of finite dimension `n`, with its Borel σ-algebra, the
normalised `n`-dimensional Hausdorff measure is Lebesgue measure. -/
theorem normalizedHausdorffMeasure_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    normalizedHausdorffMeasure (finrank ℝ V) V = volume := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- The normalised `n`-dimensional Hausdorff measure of `ℝⁿ = EuclideanSpace ℝ (Fin n)` is
Lebesgue measure. -/
theorem normalizedHausdorffMeasure_euclideanSpace (n : ℕ) :
    normalizedHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) = volume := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- The Riemannian volume of a finite-dimensional real inner product space `V`, viewed as a
Riemannian manifold with its constant metric and its usual distance, is Lebesgue measure. -/
theorem riemannianVolume_innerProductSpace (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    riemannianVolume 𝓘(ℝ, V) V = volume :=
  normalizedHausdorffMeasure_innerProductSpace V

end Manifold
