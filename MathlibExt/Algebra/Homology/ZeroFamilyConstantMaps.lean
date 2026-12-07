/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantValues

/-!
# Original family maps through constant systems and strict limits

A degree family map gives its literal constant-system cochain map. Native
limit projections show that the strict-limit chart carries it to the
original degree map. The ordinary coefficient-limit source chart then
carries the same original map to its additive coefficient image.

These coordinate squares do not use injectivity of either family. They
provide the actual source maps for the derived-unit computations on
injective families, rather than a supplied square of homology outputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ZeroFamilyConstantMaps

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

def map {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    ZeroFamilyConstantModels.complex X ⟶ ZeroFamilyConstantModels.complex Y :=
  ZeroDifferentialFamily.map (fun q => (SequentialConstantAdjunction.constant (C := C)).map (f q))

@[simp]
theorem map_f_app {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (q : ℤ) (n : ℕᵒᵖ) :
    ((map f).f q).app n = f q := rfl

@[simp]
theorem map_id (X : ℤ → C) : map (fun q => 𝟙 (X q)) = 𝟙 _ := by
  ext q n
  rfl

@[simp]
theorem map_comp {X Y Z : ℤ → C} (f : ∀ q, X q ⟶ Y q) (g : ∀ q, Y q ⟶ Z q) :
    map (fun q => f q ≫ g q) = map f ≫ map g := by
  ext q n
  rfl

def strictMap {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :=
  ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).mapHomologicalComplex (ComplexShape.up ℤ)).map (map f)

/-- The native constant zero-stage projection fixes the value of the
actual limit map between constant coefficient objects. -/
@[reassoc]
theorem constant_limit_map {A B : C} (f : A ⟶ B) :
    limMap ((SequentialConstantAdjunction.constant (C := C)).map f) ≫
        (SequentialConstantAdjunction.limitIso B).hom =
      (SequentialConstantAdjunction.limitIso A).hom ≫ f := by
  rw [SequentialConstantAdjunction.limitIso_hom,
    SequentialConstantAdjunction.limitIso_hom, limMap_π]
  rfl

@[reassoc]
theorem strict_map_value {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) :
    strictMap f ≫ (ZeroFamilyConstantValues.strictIso Y).hom =
      (ZeroFamilyConstantValues.strictIso X).hom ≫ ZeroDifferentialFamily.map f := by
  ext q
  exact constant_limit_map (f q)

section Coefficients

variable [EnoughInjectives C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]

@[simp]
theorem sourceComplexIso_hom_f (X : ℤ → C) (q : ℤ) :
    (ZeroFamilyConstantValues.sourceComplexIso (F := F) X).hom.f q =
      F.map (SequentialConstantAdjunction.limitIso (X q)).hom := by
  change (𝟙 _ ≫ F.map (SequentialConstantAdjunction.limitIso (X q)).hom) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The same original source map has the literal coefficient value in
the earned source-complex chart. -/
@[reassoc]
theorem sourceComplexIso_naturality {X Y : ℤ → C}
    (f : ∀ q, X q ⟶ Y q) :
    ((SequentialDerivedAdjointComparison.limC (C := C) ⋙ F)
        .mapHomologicalComplex (ComplexShape.up ℤ)).map (map f) ≫
        (ZeroFamilyConstantValues.sourceComplexIso (F := F) Y).hom =
      (ZeroFamilyConstantValues.sourceComplexIso (F := F) X).hom ≫
        ZeroDifferentialFamily.map (fun q => F.map (f q)) := by
  ext q
  simp only [HomologicalComplex.comp_f, sourceComplexIso_hom_f,
    ZeroDifferentialFamily.map_f, Functor.mapHomologicalComplex_map_f]
  change F.map (limMap ((SequentialConstantAdjunction.constant (C := C)).map (f q))) ≫
      F.map (SequentialConstantAdjunction.limitIso (Y q)).hom = _
  rw [← F.map_comp, constant_limit_map, F.map_comp]

end Coefficients

end CochainComplex.ZeroFamilyConstantMaps
