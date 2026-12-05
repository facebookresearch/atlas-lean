/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspFormCoefficients

open UpperHalfPlane

-- Weight-one cusp forms on `Γ₁(23)` are determined by finitely many positive-index coefficients.
example : ∃ n : Fin (Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma1 23) 1)) → ℕ,
    StrictMono n ∧ (∀ j, 0 < n j) ∧
      Function.Bijective fun (f : CuspForm (CongruenceSubgroup.Gamma1 23) 1) j =>
        (qExpansion 1 f).coeff (n j) :=
  CuspForm.exists_strictMono_qExpansion_coeff_bijective 23 1
