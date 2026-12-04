/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BoundaryIsomorphism
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.PrecompositionCoherence
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.TransportComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Derived families with torsion coefficients

Tensoring integer modules with `ZMod 6` supplies an additive coefficient functor.
Its value on the unit contains the nonzero tensor `2 ⊗ 1`, killed by `3`.
Negation and doubling act on this actual tensor, and their derived transformations
and natural isomorphisms preserve all short-exact-sequence connecting maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace DerivedFunctorFamilyTorsionTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev B := ModuleCat.of ℤ (ZMod 6)
private abbrev F : C ⥤ C := (curriedTensor C).obj B

private def tensorTwo : F.obj Z := (2 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)

private def scalarMap (k : ℤ) : F ⟶ F where
  app X := k • 𝟙 (F.obj X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id,
      Category.id_comp]

private def negation : F ≅ F where
  hom := scalarMap (-1)
  inv := scalarMap (-1)
  hom_inv_id := by
    ext X
    simp [scalarMap]
  inv_hom_id := by
    ext X
    simp [scalarMap]

example : (TensorProduct.rid ℤ (ZMod 6)) tensorTwo = (2 : ZMod 6) := by
  change (TensorProduct.rid ℤ (ZMod 6)) ((2 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = 2
  simp

example : tensorTwo ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.rid ℤ (ZMod 6)) h
  change (2 : ZMod 6) = 0 at hv
  exact (by decide : (2 : ZMod 6) ≠ 0) hv

example : (3 : ℤ) • tensorTwo = 0 := by
  apply (TensorProduct.rid ℤ (ZMod 6)).injective
  simpa [tensorTwo] using (by decide : (3 : ℤ) • (2 : ZMod 6) = 0)

example : (TensorProduct.rid ℤ (ZMod 6)) (((scalarMap 2).app Z).hom tensorTwo) =
    (4 : ZMod 6) := by
  change (TensorProduct.rid ℤ (ZMod 6)) ((2 : ℤ) • tensorTwo) = 4
  simpa [tensorTwo] using (by decide : (2 : ℤ) • (2 : ZMod 6) = 4)

example : (TensorProduct.rid ℤ (ZMod 6)) ((negation.hom.app Z).hom tensorTwo) =
    (4 : ZMod 6) := by
  change (TensorProduct.rid ℤ (ZMod 6)) ((-1 : ℤ) • tensorTwo) = 4
  simpa [tensorTwo] using (by decide : (-1 : ℤ) • (2 : ZMod 6) = 4)

example (n : ℕ) :
    HomologicalDeltaFunctor.Hom.app (NatTrans.leftDerivedDeltaFunctorMap (scalarMap 2)) n =
      NatTrans.leftDerived (scalarMap 2) n :=
  NatTrans.leftDerivedDeltaFunctorMap_app (scalarMap 2) n

example (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (NatTrans.leftDerived (scalarMap 2) (n + 1)).app S.X₃ ≫
        LeftDerivedDelta.LDdelta F n S hS =
      LeftDerivedDelta.LDdelta F n S hS ≫ (NatTrans.leftDerived (scalarMap 2) n).app S.X₁ :=
  LeftDerivedDelta.LDdelta_natural_functor (scalarMap 2) n S hS

example (n : ℕ) :
    HomologicalDeltaFunctor.Hom.app (NatIso.leftDerivedDeltaFunctor negation).hom n =
      (NatIso.leftDerived negation n).hom :=
  NatIso.leftDerivedDeltaFunctor_hom_app negation n

example (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (NatIso.leftDerived negation (n + 1)).hom.app S.X₃ ≫ LeftDerivedDelta.LDdelta F n S hS =
      LeftDerivedDelta.LDdelta F n S hS ≫ (NatIso.leftDerived negation n).hom.app S.X₁ :=
  NatIso.leftDerived_hom_LDdelta negation n S hS

private def comparison : (𝟭 C) ⋙ F ≅ F ⋙ (𝟭 C) :=
  Functor.leftUnitor F ≪≫ negation ≪≫ (Functor.rightUnitor F).symm

example :
    (leftDerivedTransportIso (𝟭 C) (𝟭 C) F F comparison 0).hom ≫
        Functor.whiskerLeft (𝟭 C) F.fromLeftDerivedZero =
      Functor.whiskerRight F.fromLeftDerivedZero (𝟭 C) ≫ comparison.inv :=
  leftDerivedTransportIso_hom_fromLeftDerivedZero (𝟭 C) (𝟭 C) F F comparison

example (n : ℕ) :
    leftDerivedPrecompIsoComp (𝟭 C) (𝟭 C) F n =
      leftDerivedPrecompIso ((𝟭 C) ⋙ (𝟭 C)) F n :=
  leftDerivedPrecompIsoComp_eq (𝟭 C) (𝟭 C) F n

end DerivedFunctorFamilyTorsionTests
