/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Riemannian.VolumeEuclidean

/-!
# Tests for the Riemannian volume of Euclidean space
-/

open MeasureTheory
open scoped Manifold

-- The normalised Hausdorff measure and Mathlib's Euclidean Hausdorff measure agree.
example {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    Manifold.normalizedHausdorffMeasure n X = μHE[n] :=
  Manifold.normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure n X

-- The Riemannian volume of the real line and of the complex plane is Lebesgue measure.
example : Manifold.riemannianVolume 𝓘(ℝ, ℝ) ℝ = volume :=
  Manifold.riemannianVolume_innerProductSpace ℝ

example : Manifold.riemannianVolume 𝓘(ℝ, ℂ) ℂ = volume :=
  Manifold.riemannianVolume_innerProductSpace ℂ

example (n : ℕ) :
    Manifold.normalizedHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) = volume :=
  Manifold.normalizedHausdorffMeasure_euclideanSpace n
