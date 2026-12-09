/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Magic configurations of weighted planar points

A finite planar point set with at least two points is a magic configuration when it admits a
positive weighting summing to one on every line it determines.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import WantedExt.Geometry.ConnectingLinesLowerBoundErdosProblem211Wanted

@[expose] public section

namespace MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted

open Classical in
def isMagicWeighting (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ p ∈ P, 0 < w p) ∧
    ∀ L ∈ MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211Wanted.connectingLines P,
      ∑ p ∈ P.filter (fun p => p ∈ L), w p = 1

/-- **Magic configuration of weighted planar points.** The predicate on finite sets `P` of points
in `ℝ²` holding exactly when `2 ≤ P.card` and `P` admits a magic weighting: a function `w`
with `0 < w p` for every `p ∈ P` and `∑ p ∈ P ∩ L, w p = 1` for every line `L` determined by
two distinct points of `P` (`connectingLines P`).

Source: E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, *There Are Not Too Many
Magic Configurations*, Discrete Comput. Geom. 39 (2008), 3–16, §1, pp. 3–4,
https://doi.org/10.1007/s00454-007-9023-0; The Open Problems Project, problem 65,
https://topp.openproblem.net/p65. -/
def_wanted magicConfiguration :
    { pred : Finset (EuclideanSpace ℝ (Fin 2)) → Prop //
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        pred P ↔ 2 ≤ P.card ∧ ∃ w, isMagicWeighting P w }

end MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted
