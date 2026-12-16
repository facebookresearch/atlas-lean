/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.CATZeroSpaceSharedDefs
public import MathlibExt.Topology.MetricSpace.GeodesicSpace
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

open Metric Set
open MathlibExt.Geometry.CATZeroSpaceShared

namespace MathlibExt.Geometry.CATZeroMetricConvexityWanted

/-- **Unique geodesics in a CAT(0) space vary continuously with their endpoints.** A CAT(0)
metric space admits a choice of geodesic segment from each `x` to each `y` which is unique on
`[0, dist x y]`. After normalizing every segment to the unit interval, evaluation is continuous
jointly in the two endpoints and the parameter.

Here `IsCATZero` uses the Berg--Nikolaev four-point characterization of CAT(0) geodesic spaces,
and `Metric.IsGeodesicSegment` is the repository's canonical geodesic-segment predicate.

Source: [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Proposition
II.1.4(1)][bridson1999metric]. -/
public theorem_wanted exists_continuous_unique_geodesics {X : Type*} [MetricSpace X]
    (hX : IsCATZero X) :
    ∃ γ : X → X → ℝ → X,
      (∀ x y, IsGeodesicSegment (γ x y) x y ∧
        ∀ η : ℝ → X, IsGeodesicSegment η x y →
          ∀ t ∈ Icc 0 (dist x y), η t = γ x y t) ∧
      Continuous (fun p : (X × X) × Icc (0 : ℝ) 1 =>
        γ p.1.1 p.1.2 (p.2.1 * dist p.1.1 p.1.2))

/-- **CAT(0) spaces are contractible.** Contract along the unique geodesic from a fixed base
point to each point.

Source: [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Corollary
II.1.5][bridson1999metric]. -/
public theorem_wanted contractibleSpace_of_isCATZero {X : Type*} [MetricSpace X]
    (hX : IsCATZero X) : ContractibleSpace X

/-- **The distance between constant-speed geodesics in a CAT(0) space is convex.** At normalized
time `t ∈ [0, 1]`, the distance between points on two geodesic segments is at most the affine
interpolation of the distances between their respective endpoints.

Source: [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Proposition
II.2.2][bridson1999metric]. -/
public theorem_wanted dist_geodesics_le {X : Type*} [MetricSpace X] (hX : IsCATZero X)
    {x₁ y₁ x₂ y₂ : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSegment γ₁ x₁ y₁) (hγ₂ : IsGeodesicSegment γ₂ x₂ y₂)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist (γ₁ (t * dist x₁ y₁)) (γ₂ (t * dist x₂ y₂)) ≤
      (1 - t) * dist x₁ x₂ + t * dist y₁ y₂

/-- **The Bruhat--Tits CN inequality in a CAT(0) space.** If `m` is the midpoint of the unique
geodesic segment from `q₁` to `q₂`, then its squared distance from any `p` is bounded by the
Euclidean midpoint expression.

Source: [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Lemma
II.1.9][bridson1999metric]. -/
public theorem_wanted dist_geodesic_midpoint_sq_le {X : Type*} [MetricSpace X]
    (hX : IsCATZero X) {p q₁ q₂ : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ q₁ q₂) :
    dist p (γ (dist q₁ q₂ / 2)) ^ 2 ≤
      (1 / 2 : ℝ) * dist p q₁ ^ 2 + (1 / 2 : ℝ) * dist p q₂ ^ 2 -
        (1 / 4 : ℝ) * dist q₁ q₂ ^ 2

end MathlibExt.Geometry.CATZeroMetricConvexityWanted
