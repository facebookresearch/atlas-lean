/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.AxialIsotopy

@[expose] public section

namespace AxialIsotopyTest

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean

/-- The compact axial turn fixes every point outside its outer slab at every time. -/
example (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (t : ℝ) (p : R3) (hp : rOut ≤ dist (p 0) c) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H t p = p :=
  AmbientIsotopy.compactAxialTurn_eq_self_of_le_dist c rIn rOut hrIn hradii t p hp

/-- At time one, the compact axial turn rotates every point in its inner slab through `π`. -/
example (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (p : R3) (hp : p 0 ∈ Metric.closedBall c rIn) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H 1 p =
      rotateAroundFirstAxis Real.pi p :=
  AmbientIsotopy.compactAxialTurn_one_eq_rotate_of_mem_closedBall
    c rIn rOut hrIn hradii p hp

/-- The compact axial turn fixes points on its axis, so attaching arcs can remain stationary. -/
example (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (t : ℝ) (p : R3) (hy : p 1 = 0) (hz : p 2 = 0) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H t p = p :=
  AmbientIsotopy.compactAxialTurn_eq_self_of_onAxis c rIn rOut hrIn hradii t p hy hz

/-- Applying the last time-slice of any ambient isotopy to a knot gives an isotopic knot. -/
example (K : ParametrizedKnot) (Φ : AmbientIsotopy) :
    K.Isotopic (K.ambientImage Φ 1) :=
  K.isotopic_ambientImage Φ

/-- Reflecting a parametrized knot twice returns the original knot. -/
example (K : ParametrizedKnot) : K.mirror.mirror = K :=
  K.mirror_mirror

/-- A half-turn is a genuine ambient isotopy whose final map is axial rotation through `π`. -/
example (p : R3) : AmbientIsotopy.halfTurn.H 1 p = rotateAroundFirstAxis Real.pi p :=
  AmbientIsotopy.halfTurn_one p

end AxialIsotopyTest
