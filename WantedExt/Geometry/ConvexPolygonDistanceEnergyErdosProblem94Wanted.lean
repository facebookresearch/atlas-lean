/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Squared distance multiplicities of convex polygons (Erdős Problem 94)

Erdős Problem 94: suppose `n` points in `ℝ²` determine a convex polygon and the set of distances
between them is `{u_1, …, u_t}`. Suppose `u_i` appears as the distance between `f(u_i)` many pairs
of points. Then `∑_i f(u_i)² ≪ n³`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
public import MathlibExt.Geometry.ConvexPolygonDistanceEnergy
