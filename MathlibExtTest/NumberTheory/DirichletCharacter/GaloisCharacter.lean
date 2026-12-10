/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.GaloisCharacter
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open MetaMathlibExt.DirichletGalois

-- The character of `Gal(Q̄/ℚ)` attached to a Dirichlet character mod `4` has finite image.
example (χ : DirichletCharacter ℂ 4) :
    (Set.range (χ.toUnitHom.comp ((modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 4)).comp
      (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (AlgebraicClosure ℚ))))).Finite :=
  (dirichletCharacter_comp_kappa χ).2.1

-- A Frobenius element at a place above `5` acts on the `4`-th roots of unity by `χ(5)`.
example (χ : DirichletCharacter ℂ 4) (P : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (hP : P.IsMaximal) (h5 : ((5 : ℕ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ P)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : IsArithFrobAt ℤ σ P) :
    ((χ.toUnitHom.comp ((modularCyclotomicCharacter (AlgebraicClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) 4)).comp
      (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (AlgebraicClosure ℚ))) σ : ℂˣ) : ℂ) = χ (5 : ℕ) :=
  ((dirichletCharacter_comp_kappa χ).2.2.2 5 Nat.prime_five (by norm_num) P hP h5).2 σ hσ
