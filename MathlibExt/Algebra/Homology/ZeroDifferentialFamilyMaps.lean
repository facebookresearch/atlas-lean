/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyProduct
public import MathlibExt.Algebra.Homology.AdjointKInjectiveTransport
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedModels

/-!
# Actual unbounded zero-family maps and derived coefficient values

Native zero-differential homology maps are exactly their original degree
maps under the earned homology isomorphisms. Additive coefficients give the
actual mapped zero family through identity component maps. If the family
objects are injective, the existing product proof earns K-injectivity and
the original native right-derived unit computes this original complex.

An exact left coefficient adjoint also earns injectivity of the right
coefficient image degrees. These are direct computations of actual families
and original maps, not a replacement construction or supplied output chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroDifferentialFamilyMaps

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

@[reassoc]
theorem homology_map {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    homologyMap (ZeroDifferentialFamily.map f) q ≫ (ZeroDifferentialFamily.homologyIso Y q).hom =
      (ZeroDifferentialFamily.homologyIso X q).hom ≫ f q := by
  haveI : IsIso ((ZeroDifferentialFamily.complex Y).pOpcycles q) :=
    (ZeroDifferentialFamily.complex Y).isIso_pOpcycles (q - 1) q (by simp) rfl
  apply (cancel_mono (ZeroDifferentialFamily.complex Y).pOpcycles q).1
  rw [Category.assoc, ZeroDifferentialFamily.homologyIso_hom_pOpcycles,
    homologyι_naturality, ← ZeroDifferentialFamily.homologyIso_hom_pOpcycles,
    Category.assoc, p_opcyclesMap] <;> rfl

variable (F : C ⥤ D) [F.Additive]

def coefficientIso (X : ℤ → C) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (ZeroDifferentialFamily.complex X) ≅
      ZeroDifferentialFamily.complex (fun q => F.obj (X q)) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by simp [ZeroDifferentialFamily.complex])

@[simp]
theorem coefficientIso_hom_f (X : ℤ → C) (q : ℤ) : (coefficientIso F X).hom.f q = 𝟙 _ := rfl

@[reassoc]
theorem coefficientIso_naturality {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (ZeroDifferentialFamily.map f) ≫
        (coefficientIso F Y).hom =
      (coefficientIso F X).hom ≫ ZeroDifferentialFamily.map (fun q => F.map (f q)) := by
  ext q
  simp only [HomologicalComplex.comp_f, coefficientIso_hom_f,
    Functor.mapHomologicalComplex_map_f, ZeroDifferentialFamily.map,
    Category.comp_id, Category.id_comp]

section Derived

variable [EnoughInjectives C] [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory D] (X : ℤ → C)
  [∀ q : ℤ, Injective (X q)]

local instance : (ZeroDifferentialFamily.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective X

/-- The original native unit computes this original unbounded zero family
through its already earned product K-injectivity. -/
theorem unit_isIso : IsIso (UnboundedRightDerived.unit F (ZeroDifferentialFamily.complex X)) :=
  UnboundedRightDerived.unit_isIso_of_isKInjective F _

def derivedValueIso :
    (UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj (ZeroDifferentialFamily.complex X)) ≅
      DerivedCategory.Q.obj (ZeroDifferentialFamily.complex (fun q => F.obj (X q))) :=
  (UnboundedRightDerived.computationIso F (ZeroDifferentialFamily.complex X)).symm ≪≫
    DerivedCategory.Q.mapIso (coefficientIso F X)

end Derived

section Adjoint

variable {F} {L : D ⥤ C} [L.Additive] (adj : L ⊣ F)
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

theorem coefficient_degree_injective (q : ℤ) : Injective (F.obj (X q)) :=
  adj.map_injective (X q) inferInstance

end Adjoint

end CochainComplex.ZeroDifferentialFamilyMaps
