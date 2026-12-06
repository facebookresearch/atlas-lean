/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.ProperOfGeodesic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for properness of complete, locally compact geodesic spaces

These examples apply the properness criterion to abstract complete geodesic spaces, under local
compactness, weak local compactness or compact balls of positive radius, and use the equivalences
between properness and (weak) local compactness for complete geodesic spaces.
-/

@[expose] public section

open Metric

namespace MathlibExtTest.Topology.MetricSpace.ProperOfGeodesic

-- A complete, locally compact geodesic metric space is proper.
example {X : Type*} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsGeodesicSpace X) : ProperSpace X :=
  hX.properSpace

-- Compact closed balls of positive radius around every point suffice for all closed balls to be
-- compact.
example {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : IsGeodesicSpace X)
    (h : ∀ y : X, ∃ r, 0 < r ∧ IsCompact (closedBall y r)) (x : X) :
    IsCompact (closedBall x 100) :=
  hX.isCompact_closedBall h x 100

-- Weak local compactness suffices.
example {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [WeaklyLocallyCompactSpace X]
    (hX : IsGeodesicSpace X) (x : X) (r : ℝ) : IsCompact (closedBall x r) :=
  have := hX.properSpace
  isCompact_closedBall x r

example {X : Type*} [MetricSpace X] [CompleteSpace X] (hX : IsGeodesicSpace X) :
    ProperSpace X ↔ WeaklyLocallyCompactSpace X :=
  hX.properSpace_iff_weaklyLocallyCompactSpace

-- A real Banach space is proper exactly when it is locally compact.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ProperSpace E ↔ LocallyCompactSpace E :=
  (isGeodesicSpace_of_normedSpace E).properSpace_iff

end MathlibExtTest.Topology.MetricSpace.ProperOfGeodesic
