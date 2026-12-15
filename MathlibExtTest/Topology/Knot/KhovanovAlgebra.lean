/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.KhovanovAlgebra

@[expose] public section

namespace KhovanovAlgebraTest

open TensorProduct
open MathlibExt.Topology.Knot.Khovanov
open MathlibExt.Topology.Knot.Khovanov.KhovanovAlgebra

/-! The multiplication table of `m` over `ℤ`. -/

example : mul ℤ (1 ⊗ₜ 1) = 1 := by simp
example : mul ℤ (1 ⊗ₜ X ℤ) = X ℤ := by simp
example : mul ℤ (X ℤ ⊗ₜ 1) = X ℤ := by simp
example : mul ℤ (X ℤ ⊗ₜ X ℤ) = 0 := by simp [← sq]

/-! The comultiplication, unit and counit over `ℤ`. -/

example : comul ℤ 1 = 1 ⊗ₜ X ℤ + X ℤ ⊗ₜ 1 := by simp
example : comul ℤ (X ℤ) = X ℤ ⊗ₜ X ℤ := by simp
example : unit ℤ 1 = 1 := by simp
example : counit ℤ 1 = 0 := by simp
example : counit ℤ (X ℤ) = 1 := by simp

/-- The comultiplication on a general element `a + b X`. -/
example (a b : ℤ) :
    comul ℤ (a • 1 + b • X ℤ) = a • (1 ⊗ₜ X ℤ + X ℤ ⊗ₜ 1) + b • (X ℤ ⊗ₜ X ℤ) := by
  rw [map_add, LinearMap.map_smul, LinearMap.map_smul, comul_one, comul_X]

/-! The algebra is not degenerate: `X ≠ 0`, `X ≠ 1` and `1 ≠ 0` over `ℤ`. -/

example : X ℤ ≠ 0 := fun h ↦ by simpa [h] using counit_X ℤ
example : X ℤ ≠ 1 := fun h ↦ by simpa [h] using counit_X ℤ
example : (1 : KhovanovAlgebra ℤ) ≠ 0 := fun h ↦ by simpa [h] using coeff_one_zero ℤ

/-! The quantum grading: `1` in degree `1`, `X` in degree `-1`, nothing in degree `0`. -/

example : (1 : KhovanovAlgebra ℤ) ∈ grading ℤ 1 := by
  simp [grading, Submodule.mem_span_singleton_self]
example : X ℤ ∈ grading ℤ (-1) := by
  simp [grading, Submodule.mem_span_singleton_self]
example : grading ℤ 0 = ⊥ := by simp [grading]
example : grading ℤ 2 = ⊥ := by simp [grading]

/-! The ground ring sits in degree `0`. -/

example : ZGrading.base ℤ 0 = ⊤ := by simp [ZGrading.base]
example : ZGrading.base ℤ 1 = ⊥ := by simp [ZGrading.base]

/-! The degree shift follows `(M{k})_j = M_{j - k}`: `X` has degree `-1 + 2 = 1` after a shift by
`2`, and `1` has degree `1 + 2 = 3`. -/

example : X ℤ ∈ ZGrading.shift (grading ℤ) 2 1 := by
  simp [ZGrading.shift, grading, Submodule.mem_span_singleton_self]
example : (1 : KhovanovAlgebra ℤ) ∈ ZGrading.shift (grading ℤ) 2 3 := by
  simp [ZGrading.shift, grading, Submodule.mem_span_singleton_self]
example : ZGrading.shift (grading ℤ) 2 (-1) = ⊥ := by simp [ZGrading.shift, grading]

end KhovanovAlgebraTest
