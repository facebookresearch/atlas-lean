/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.Map
public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.CategoryTheory.DGSource.LinearHomComplex

/-!
# Compatibility names for the canonical linear Hom complex

The unbounded product Hom complex and its two-variable functor are the existing native and
DGSource constructions. These abbreviations retain the previously published names without
constructing a second complex, functor or scalar-forgetting isomorphism. New clients use the
canonical API directly.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uR

variable (R : Type uR) [Ring R]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear R C]

/-- Compatibility name for Mathlib's module-valued unbounded Hom complex. -/
@[implicit_reducible]
abbrev linearComplex (K L : CochainComplex C ℤ) := CochainComplex.linearHomComplex R K L

/-- Compatibility name for the canonical simultaneous precomposition/postcomposition map. -/
abbrev linearComplexMap {K K' L L' : CochainComplex C ℤ} (f : K' ⟶ K) (g : L ⟶ L') :=
  MathlibExt.DGSource.linearHomComplexMap R f g

/-- Compatibility name for the identity law of the canonical simultaneous map. -/
@[simp]
abbrev linearComplexMap_id (K L : CochainComplex C ℤ) :=
  MathlibExt.DGSource.linearHomComplexMap_id R K L

/-- Compatibility name for the composition law of the canonical simultaneous map. -/
abbrev linearComplexMap_comp {K K' K'' L L' L'' : CochainComplex C ℤ}
    (f : K' ⟶ K) (f' : K'' ⟶ K') (g : L ⟶ L') (g' : L' ⟶ L'') :=
  MathlibExt.DGSource.linearHomComplexMap_comp R f f' g g'

/-- Compatibility name for the canonical unbounded product Hom bifunctor. -/
@[implicit_reducible]
abbrev linearFunctor (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C] :=
  MathlibExt.DGSource.linearHomComplexFunctor R (C := C)

/-- Compatibility theorem exposing the canonical fixed-source additive instance. -/
abbrev linearFunctor_obj_additive (C : Type uC) [Category.{vC} C]
    [Preadditive C] [Linear R C] (K : (CochainComplex C ℤ)ᵒᵖ) :=
  MathlibExt.DGSource.linearHomComplexFunctor_obj_additive R K

/-- Compatibility theorem exposing the canonical contravariant additive instance. -/
abbrev linearFunctor_additive (C : Type uC) [Category.{vC} C]
    [Preadditive C] [Linear R C] :=
  MathlibExt.DGSource.linearHomComplexFunctor_additive R (C := C)

attribute [instance] linearFunctor_obj_additive linearFunctor_additive

/-- Compatibility name for the existing identity-on-cochains scalar-forgetting comparison. -/
abbrev linearComplexForgetIso (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C]
    (K L : CochainComplex C ℤ) := MathlibExt.DGSource.forget₂LinearHomComplexIso R K L

/-- Compatibility theorem for the canonical scalar-forgetting naturality law. -/
@[reassoc]
theorem linearComplexForgetIso_naturality
    (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C]
    {K K' L L' : CochainComplex C ℤ} (f : K' ⟶ K) (g : L ⟶ L') :
    ((forget₂ (ModuleCat.{vC} R) AddCommGrpCat.{vC}).mapHomologicalComplex (.up ℤ)).map
        (linearComplexMap R f g) ≫ (linearComplexForgetIso R C K' L').hom =
      (linearComplexForgetIso R C K L).hom ≫ HomComplex.map f g :=
  MathlibExt.DGSource.forget₂LinearHomComplexIso_naturality R f g

end CochainComplex.HomComplex

namespace ModuleCat

universe u v

/-- Module-category specialization of the canonical unbounded linear Hom bifunctor. -/
abbrev homComplexFunctor (R : Type u) [CommRing R] :
    (CochainComplex (ModuleCat.{v} R) ℤ)ᵒᵖ ⥤ CochainComplex (ModuleCat.{v} R) ℤ ⥤
      CochainComplex (ModuleCat.{v} R) ℤ :=
  MathlibExt.DGSource.linearHomComplexFunctor R (C := ModuleCat.{v} R)

end ModuleCat
