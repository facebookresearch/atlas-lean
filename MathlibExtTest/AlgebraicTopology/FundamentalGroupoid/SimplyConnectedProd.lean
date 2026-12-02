/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Contractible
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd

@[expose] public section

namespace MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd

-- The instance applies to arbitrary simply connected factors, also iterated.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y × X) :=
  inferInstance

-- In particular any two paths in a product of simply connected spaces are homotopic.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    [SimplyConnectedSpace Y] {a b : X × Y} (p q : Path a b) : p.Homotopic q :=
  SimplyConnectedSpace.paths_homotopic p q

-- A concrete case: the plane `ℝ × ℝ`, with the named instance.
example : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.prod

end MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd
