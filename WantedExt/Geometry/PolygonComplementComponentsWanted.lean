/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.PolygonComplementComponents
public import WantedExt.Geometry.SegmentVisibilityShared

/-!
# The upper component bound for a simple polygon

The geometric assertion is stated for the cyclic vertex data themselves. It assumes neither a
Jordan parametrization nor a partition or covering of the complement by two connected pieces.
-/

public section

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared

/-- **The complement of a simple polygon has at most two connected components.** The boundary
is the union of all closed cyclic edges, including the last-to-first edge. Components are
those of its *entire* complement, not just points on generic vertical lines. The statement
needs neither distinct vertex abscissas nor the at-least-two assertion based on ray parity.

J. Erickson, *Computational Topology* (2023), chapter 1, §1.2, Lemma ≤2, p. 3. -/
public theorem_wanted simplePolygon_complement_components_le_two {n : ℕ}
    {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ENat.card (ConnectedComponents ↥(⋃ i, edge v i)ᶜ) ≤ 2

end EuclideanGeometry
