/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive
public import MathlibExt.Algebra.Homology.Linear
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Linearity of right-derived functors

For a linear additive functor between linear abelian categories, its
right-derived functors are linear. Injective-resolution lifts, the
homotopy quotient and homology preserve the scalar action.

Right derivation also preserves sums and scalar multiples of natural transformations. The
scalar law requires only an R-linear target; the source needs injective resolutions but no
R-linear structure. The scalar semiring, source and target universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category

universe t u v u' v'

namespace CategoryTheory

variable (R : Type t) [Semiring R]

/-- Injective resolutions retain a supplied category scalar action. -/
instance injectiveResolutions_linear
    (C : Type u) [Category.{v} C] [Abelian C] [CategoryTheory.Linear R C]
    [HasInjectiveResolutions C] : (injectiveResolutions C).Linear R where
  map_smul {X Y} f r := by
    dsimp [injectiveResolutions]
    suffices h : (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (r • f) (injectiveResolution Y)
          (injectiveResolution X)) =
      (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map
        (r • InjectiveResolution.desc f (injectiveResolution Y)
          (injectiveResolution X)) by
      rw [h]
      exact (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map_smul r _
    apply HomotopyCategory.eq_of_homotopy
    apply InjectiveResolution.descHomotopy (r • f)
    · exact InjectiveResolution.desc_commutes (r • f) _ _
    · rw [Linear.comp_smul, InjectiveResolution.desc_commutes f,
        Functor.map_smul, Linear.smul_comp]

/-- The right-derived functors of a linear additive functor are linear. -/
instance Functor.rightDerived_linear
    {C : Type u} [Category.{v} C] [Abelian C] [CategoryTheory.Linear R C]
    [HasInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Additive] [CategoryTheory.Functor.Linear R F] (n : ℕ) :
    (F.rightDerived n).Linear R := by
  dsimp only [Functor.rightDerived, Functor.rightDerivedToHomotopyCategory]
  infer_instance

namespace NatTrans

section Additive

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Right derivation preserves sums of natural transformations between additive functors
from an abelian category with injective resolutions to an abelian category. -/
@[simp]
theorem rightDerived_add (α β : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (α + β) n = NatTrans.rightDerived α n + NatTrans.rightDerived β n := by
  ext X
  let I := injectiveResolution X
  rw [NatTrans.app_add, InjectiveResolution.rightDerived_app_eq (α + β) I n,
    InjectiveResolution.rightDerived_app_eq α I n,
    InjectiveResolution.rightDerived_app_eq β I n]
  have h : (NatTrans.mapHomologicalComplex (α + β) (ComplexShape.up ℕ)).app I.cocomplex =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex +
        (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex := by
    ext i
    rfl
  rw [h, CategoryTheory.Functor.map_add]
  simp only [Preadditive.comp_add, Preadditive.add_comp]

end Additive

section Scalar

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [CategoryTheory.Linear R D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Right derivation preserves scalar multiples of natural transformations between additive
functors into an R-linear abelian category. Only the target carries the semiring scalar action;
the abelian source requires injective resolutions and no R-linear structure. -/
@[simp]
theorem rightDerived_smul (r : R) (α : F ⟶ G) (n : ℕ) :
    NatTrans.rightDerived (r • α) n = r • NatTrans.rightDerived α n := by
  ext X
  let I := injectiveResolution X
  rw [NatTrans.app_smul, InjectiveResolution.rightDerived_app_eq (r • α) I n,
    InjectiveResolution.rightDerived_app_eq α I n]
  have h : (NatTrans.mapHomologicalComplex (r • α) (ComplexShape.up ℕ)).app I.cocomplex =
      r • (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex := by
    ext i
    rfl
  rw [h, CategoryTheory.Functor.map_smul]
  simp only [CategoryTheory.Linear.comp_smul, CategoryTheory.Linear.smul_comp]

/-- In every fixed degree, right derivation is a scalar-linear map on natural-transformation
Hom groups. The abelian source needs injective resolutions; its own scalar structure and
linearity of the two input additive functors are unnecessary. -/
def rightDerivedHomLinearMap (n : ℕ) :
    (F ⟶ G) →ₗ[R] (F.rightDerived n ⟶ G.rightDerived n) where
  toFun α := NatTrans.rightDerived α n
  map_add' α β := NatTrans.rightDerived_add α β n
  map_smul' r α := NatTrans.rightDerived_smul R r α n

end Scalar

end NatTrans

end CategoryTheory
