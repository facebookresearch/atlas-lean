/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FiniteDimensionalArithmetic

open scoped MatrixGroups

-- The weight-one cusp forms on `Γ₁(23)` form a finite-dimensional space, found by instance search.
example : FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma1 23) 1) := inferInstance

-- So do the modular forms of every weight on `Γ₁(N)`, `N ≥ 1`.
example (N : ℕ) [NeZero N] (k : ℤ) :
    FiniteDimensional ℂ (ModularForm (CongruenceSubgroup.Gamma1 N) k) := inferInstance

#check @ModularForm.sturm_bound_of_isArithmetic
#check @ModularForm.sturm_bound_Gamma1
#check @CuspForm.finiteDimensional_of_isArithmetic
