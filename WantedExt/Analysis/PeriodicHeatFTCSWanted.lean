/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Topology.Instances.AddCircle.Defs
public import MathlibExt.Analysis.PeriodicHeatFTCS

/-!
# Periodic FTCS discretization of the one-dimensional heat equation
-/

@[expose] public section

namespace MathlibExt.Analysis.PeriodicHeatFTCSWanted

/-- **The weighted discrete ℓ² norm.**
For $N>0$ and $v:\mathbb Z/N\mathbb Z\to\mathbb C$, the weighted discrete ℓ² norm is
$\left(\Delta x\sum_{j\in\mathbb Z/N\mathbb Z}|v_j|^2\right)^{1/2}$, where $\Delta x=2\pi/N$. -/
noncomputable def discreteL2Norm (N : ℕ) [NeZero N] (v : ZMod N → ℂ) : ℝ :=
  Real.sqrt (spatialStep N * ∑ j, ‖v j‖ ^ 2)

end MathlibExt.Analysis.PeriodicHeatFTCSWanted
