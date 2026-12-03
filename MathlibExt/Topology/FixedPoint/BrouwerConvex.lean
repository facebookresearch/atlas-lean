/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Topology.FixedPoint.Brouwer
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

@[expose] public section

namespace MathlibExt.Topology.FixedPoint

/-- Brouwer fixed-point theorem for nonempty compact convex sets in Euclidean space. -/
theorem brouwer_fixedPoint_of_isCompact_convex
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_nonempty : K.Nonempty) (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f K) (hf_maps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x :=
  MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    hK_compact hK_convex hK_nonempty hf_cont hf_maps

end MathlibExt.Topology.FixedPoint
