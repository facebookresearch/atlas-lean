/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Additive and scalar maps on right-derived natural transformations

For additive functors between abelian categories, right derivation preserves sums of
natural transformations. If the target is linear over a semiring, it also preserves
scalar multiples and defines a linear map on each natural-transformation Hom group.
Only the target needs the scalar action; the source has injective resolutions.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category
universe t u v u' v'
namespace CategoryTheory
variable (R : Type t) [Semiring R]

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
