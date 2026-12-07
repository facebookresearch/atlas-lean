/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.NebentypusHeckeEigenvalueIntegral

open MetaMathlibExt.IntegralModelWeightOne

-- The value of a Dirichlet character modulo `7` at `3` has a positive integer multiple in `ℤ[ε]`.
example (ε : DirichletCharacter ℂ 7) :
    ∃ D : ℕ, 0 < D ∧ (D : ℂ) * ε 3 ∈ Algebra.adjoin ℤ (Set.range ε) :=
  exists_nat_mul_mem_adjoin ε (IntermediateField.subset_adjoin ℚ _ ⟨3, rfl⟩)

-- Under the integral structure, a form of type `(1, ε)` on `Γ₀(23)` is a `ℂ`-combination of
-- forms of type `(1, ε)` with coefficients in `ℤ[ε]`.
example (h : ModularForm.HasIntegralStructureGamma1 23 1) (ε : DirichletCharacter ℂ 23)
    (f : ModularForm (CongruenceSubgroup.Gamma1 23) 1) (hf : ModularForm.HasNebentypus ε f) :
    f ∈ Submodule.span ℂ (nebentypusIntLattice 23 1 ε :
      Set (ModularForm (CongruenceSubgroup.Gamma1 23) 1)) :=
  mem_span_nebentypusIntLattice h hf

/-- The identity stabiliser element restricts to the identity on the lattice. -/
example (ε : DirichletCharacter ℂ 7) (v : latticeInt 1 ε) : restrictLattice 1 ε 1 v = v := rfl

/-- Evaluating the identity stabiliser element at a form returns that form. -/
example (ε : DirichletCharacter ℂ 7) (f : ModularForm (CongruenceSubgroup.Gamma1 7) 1) :
    evalLattice (ε := ε) f 1 = f := rfl
