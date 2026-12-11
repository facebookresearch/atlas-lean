/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Lattice.SmoothingParameter

/-! # The dual lattice and the smoothing parameter -/

namespace CSLibExtTest.Crypto.Lattice.SmoothingParameter

open Cslib.Crypto.SmoothingParameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual of the zero submodule is everything. -/
example : dualLattice (⊥ : Submodule ℤ E) = ⊤ := by
  ext y
  simp [dualLattice, LinearMap.BilinForm.mem_dualSubmodule]

/-- Every vector of the dual has integer inner product with every lattice vector. -/
example (L : Submodule ℤ E) (y : E) (hy : y ∈ dualLattice L) (x : E) (hx : x ∈ L) :
    inner ℝ y x ∈ (1 : Submodule ℤ ℝ) :=
  (LinearMap.BilinForm.mem_dualSubmodule _).mp hy x hx

/-- The smoothing parameter is the infimum of the admissible widths. -/
example [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ε : ℝ) :
    smoothingParameter L ε = sInf {s : ℝ | 0 < s ∧
      Cslib.Crypto.DiscreteGaussian.gaussianMass (E := E) (1 / s) 0
        (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε} :=
  rfl

end CSLibExtTest.Crypto.Lattice.SmoothingParameter
