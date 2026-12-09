/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JFunctionGamma0Invariant

open scoped MatrixGroups

#check @WLight.jFunction_heckeDiagMatrix_smul_of_mem_Gamma0

/-- At level `1` every element of `SL(2, ℤ)` lies in `Γ₀(1)`, so `j(γτ) = j(τ)` after scaling by
`1`. -/
example (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    WLight.jFunction (ModularForm.heckeDiagMatrix 1 • (γ • τ)) =
      WLight.jFunction (ModularForm.heckeDiagMatrix 1 • τ) :=
  WLight.jFunction_heckeDiagMatrix_smul_of_mem_Gamma0 1
    (CongruenceSubgroup.Gamma0_mem.2 (Subsingleton.elim _ _)) τ
