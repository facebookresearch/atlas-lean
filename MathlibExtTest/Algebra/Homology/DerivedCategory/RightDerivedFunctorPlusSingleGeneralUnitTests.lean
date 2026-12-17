/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle

/-!
# The literal degree-zero unit and augmentation comparisons

The examples retain independent object, morphism and derived-category
universes. They use the actual bounded-derived unit, actual supplied
injective-resolution augmentation maps, and original coefficient morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory HomologicalComplex

namespace RightDerivedFunctorPlusSingleZeroUnitTests

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

example :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom = F.toRightDerivedZero :=
  F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero

example (A : C) :
    (F.rightDerivedFunctorPlusSingleUnitZeroSourceIso).inv.app A ≫
      (DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor C 0).obj A)) ≫
      (F.rightDerivedFunctorPlusSingleUnitZeroTargetIso).hom.app A ≫
      (F.rightDerivedFunctorPlusSingleIso 0).hom.app A = F.toRightDerivedZero.app A :=
  F.rightDerivedFunctorPlusUnith_single_zero_comp_singleIso A

example (A : C) (P : InjectiveResolution A) :
    (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (P.isoRightDerivedObj F 0).hom =
      P.toRightDerivedZero' F ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex).isoHomologyπ₀.hom :=
  F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution A P

example {A B : C} (f : A ⟶ B) (P : InjectiveResolution A) (Q : InjectiveResolution B)
    (φ : InjectiveResolution.Hom P Q f) :
    F.map f ≫ (F.rightDerivedFunctorPlusSingleUnit 0).app B ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app B ≫ (Q.isoRightDerivedObj F 0).hom =
      (F.rightDerivedFunctorPlusSingleUnit 0).app A ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app A ≫ (P.isoRightDerivedObj F 0).hom ≫
        homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) 0 :=
  F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution_naturality f P Q φ

section LeftExact

variable [PreservesFiniteLimits F]

example :
    F.rightDerivedFunctorPlusSingleIso 0 = F.rightDerivedFunctorPlusSingleZeroIso :=
  F.rightDerivedFunctorPlusSingleIso_zero_eq_singleZeroIso

example :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ (F.rightDerivedFunctorPlusSingleIso 0).hom ≫
      F.rightDerivedZeroIsoSelf.hom = 𝟙 F :=
  F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_comp_self

end LeftExact

end RightDerivedFunctorPlusSingleZeroUnitTests
