/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
public import Mathlib.Analysis.Convex.Topology
public import CSLibExt.ComputerScience.VoronoiDiagram

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

end Cslib.Algorithms.Lean.Geometry
