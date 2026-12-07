/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Basic.Denumerable

/-!
# Actual zero-differential cochain families

A family indexed by all integers gives its literal cochain complex with
zero differentials. Its single-degree projections and inclusions use the
original native single-complex maps. Native opcycle and homology inclusion
isomorphisms identify its cohomology with the original degree object.
No boundedness or output homology chart is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroDifferentialFamily

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

def complex (X : ℤ → C) : CochainComplex C ℤ where
  X := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def map {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) : complex X ⟶ complex Y where
  f := f
  comm' _ _ _ := by simp [complex]

@[simp]
theorem map_f {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (q : ℤ) : (map f).f q = f q := rfl

@[simp]
theorem map_id (X : ℤ → C) : map (fun q => 𝟙 (X q)) = 𝟙 (complex X) := rfl

@[simp]
theorem map_comp {X Y Z : ℤ → C} (f : ∀ q, X q ⟶ Y q) (g : ∀ q, Y q ⟶ Z q) :
    map (fun q => f q ≫ g q) = map f ≫ map g := rfl

@[simp]
theorem map_zero (X Y : ℤ → C) : map (fun q => (0 : X q ⟶ Y q)) = 0 := rfl

@[simp]
theorem map_add {X Y : ℤ → C} (f g : ∀ q, X q ⟶ Y q) :
    map (fun q => f q + g q) = map f + map g := rfl

def project (X : ℤ → C) (q : ℤ) : complex X ⟶ (single C (ComplexShape.up ℤ) q).obj (X q) :=
  mkHomToSingle (𝟙 (X q)) (fun _ _ => by simp [complex])

def include (X : ℤ → C) (q : ℤ) : (single C (ComplexShape.up ℤ) q).obj (X q) ⟶ complex X :=
  mkHomFromSingle (𝟙 (X q)) (fun _ _ => by simp [complex])

/-- The original single projection retains the literal degree map. -/
@[reassoc]
theorem project_naturality {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    map f ≫ project Y q = project X q ≫ (single C (ComplexShape.up ℤ) q).map (f q) := by
  apply to_single_hom_ext
  simp only [HomologicalComplex.comp_f, map_f, project, mkHomToSingle_f,
    single_map_f_self, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem include_naturality {X Y : ℤ → C} (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    include X q ≫ map f = (single C (ComplexShape.up ℤ) q).map (f q) ≫ include Y q := by
  apply from_single_hom_ext
  simp only [HomologicalComplex.comp_f, map_f, include, mkHomFromSingle_f,
    single_map_f_self, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]

@[simp]
theorem include_project (X : ℤ → C) (q : ℤ) : include X q ≫ project X q = 𝟙 _ := by
  apply from_single_hom_ext
  simp only [include, project, HomologicalComplex.comp_f, mkHomFromSingle_f, mkHomToSingle_f,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id, HomologicalComplex.id_f]

/-- Both native zero-differential isomorphisms retain the actual quotient
and inclusion of the original degree object. -/
def homologyIso (X : ℤ → C) (q : ℤ) : (complex X).homology q ≅ X q :=
  (complex X).isoHomologyι q (q + 1) (by simp) rfl ≪≫
    ((complex X).pOpcyclesIso (q - 1) q (by simp) rfl).symm

@[reassoc]
theorem homologyIso_hom_pOpcycles (X : ℤ → C) (q : ℤ) :
    (homologyIso X q).hom ≫ (complex X).pOpcycles q = (complex X).homologyι q := by
  simp only [homologyIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pOpcyclesIso_inv_hom_id, Category.comp_id, isoHomologyι_hom]

end CochainComplex.ZeroDifferentialFamily
