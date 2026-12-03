/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling

/-! # A triangular example of alternating margin scaling -/

@[expose] public section

open Filter Topology

namespace SinkhornMargins

/-- Starting from the triangular matrix with rows $(1,1)$ and $(0,1)$, alternating row and column
normalization to unit margins converges to the identity. The limit loses the upper-right entry
of the original support. -/
theorem_wanted marginScalingTable_upperTriangular_tendsto_one :
    Tendsto
      (marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ => 1) (fun _ => 1))
      atTop (𝓝 1)

end SinkhornMargins
