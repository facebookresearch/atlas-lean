/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.SplittingFieldDegreeFactorial

open Polynomial

/-- A cubic over `ℚ` has a splitting field of degree at most `6`. -/
example : Module.finrank ℚ (X ^ 3 - C 2 : ℚ[X]).SplittingField ≤ 6 := by
  have h := finrank_splittingField_le_factorial (X ^ 3 - C 2 : ℚ[X])
  rwa [natDegree_X_pow_sub_C, show Nat.factorial 3 = 6 by rfl] at h

/-- The splitting field of a polynomial of degree `n` is a splitting field of degree at most
`n!`. -/
example {K : Type*} [Field K] (f : K[X]) :
    IsSplittingField K f.SplittingField f ∧
      Module.finrank K f.SplittingField ≤ f.natDegree.factorial :=
  ⟨inferInstance, finrank_splittingField_le_factorial f⟩
