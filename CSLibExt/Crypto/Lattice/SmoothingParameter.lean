/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import MathlibExt.ComputerScience.DiscreteGaussian

/-!
# Smoothing parameter of a lattice

The dual lattice of a `ℤ`-submodule of a real inner-product space and the smoothing parameter
`η_ε(L)` of a full-rank lattice, defined through the Gaussian mass of the nonzero dual vectors.

## References

* D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
  Measures", SIAM Journal on Computing 37(1), 2007.
-/

@[expose] public section

namespace Cslib.Crypto.SmoothingParameter

set_option autoImplicit false

open InnerProductSpace
open scoped ENNReal

/-- **Dual lattice.** For a `ℤ`-submodule `L` of a real inner-product space `E`, the dual
lattice `L^*` is Mathlib's `LinearMap.BilinForm.dualSubmodule` applied to `innerₗ E`:
vectors `y` with `innerₗ E y x ∈ (1 : Submodule ℤ ℝ)` for all `x ∈ L`. By
real-inner-product symmetry this is `⟪x, y⟫ ∈ ℤ` (as a real number). -/
noncomputable def dualLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

/-- **Smoothing parameter of a lattice.** For a full-rank lattice `L` in a
finite-dimensional real inner-product space and `ε : ℝ`, the smoothing parameter `η_ε(L)`
is the infimum of the widths `s > 0` with
`gaussianMass (1 / s) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε`, where
`dualLattice L` is the dual lattice. Here the mass is `gaussianMass (1 / s) 0` evaluated
on the nonzero points of the dual. The right side is `ENNReal.ofReal ε`, which is `0` for
`ε ≤ 0`; for `ε > 0` this is the usual `ρ_{1/s}(L^* ∖ {0}) ≤ ε`. Discreteness and full
rank are expressed by `DiscreteTopology L` and `IsZLattice ℝ L`.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on
Gaussian Measures", SIAM Journal on Computing 37(1), 2007. -/
noncomputable def smoothingParameter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (ε : ℝ) : ℝ :=
  sInf { s : ℝ | 0 < s ∧
    Cslib.Crypto.DiscreteGaussian.gaussianMass (E := E) (1 / s) 0
      (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε }

end Cslib.Crypto.SmoothingParameter
