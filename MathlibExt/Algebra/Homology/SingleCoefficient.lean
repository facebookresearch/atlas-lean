/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Coefficient comparison of the native single-degree functor

An additive coefficient functor maps a native single-degree complex to the
native single-degree complex of the mapped coefficient. The comparison below
uses the original self-degree charts and the unique isomorphisms between the
actual zero objects in the remaining degrees. It is natural in the original
coefficient object and retains an explicit formula in the supported degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex.SingleCoefficient

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type w} (c : ComplexShape ι) (i : ι)
  (F : C ⥤ D) [F.Additive]

/-- Native self-degree charts give the supported component; actual zero
objects give every other component. -/
def component (X : C) (n : ι) :
    F.obj (((single C c i).obj X).X n) ≅ ((single D c i).obj (F.obj X)).X n := by
  classical
  exact if hn : n = i then by
    subst n
    exact F.mapIso (singleObjXSelf c i X) ≪≫ (singleObjXSelf c i (F.obj X)).symm
  else by
    have hC := isZero_single_obj_X c i X n hn
    have hFC : IsZero (F.obj (((single C c i).obj X).X n)) := by
      rw [IsZero.iff_id_eq_zero]
      rw [← F.map_id, hC.eq_of_src (𝟙 _) 0, F.map_zero]
    exact IsZero.iso hFC (isZero_single_obj_X c i (F.obj X) n hn)

/-- The coefficient comparison is built on the actual native complexes. -/
def iso (X : C) :
    (F.mapHomologicalComplex c).obj ((single C c i).obj X) ≅
      (single D c i).obj (F.obj X) :=
  Hom.isoOfComponents (component c i F X) (fun n m hnm => by
    simp only [Functor.mapHomologicalComplex_obj_d, single_obj_d, F.map_zero,
      CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero])

/-- The supported-degree comparison sends the native target chart to the
mapped original source chart. -/
@[reassoc]
theorem iso_hom_f_self (X : C) :
    (iso c i F X).hom.f i ≫ (singleObjXSelf c i (F.obj X)).hom =
      F.map (singleObjXSelf c i X).hom := by
  change (component c i F X i).hom ≫ _ = _
  simp only [component, dif_pos rfl, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Its inverse retains the same literal supported-degree chart. -/
@[reassoc]
theorem iso_inv_f_self (X : C) :
    (singleObjXSelf c i (F.obj X)).inv ≫ (iso c i F X).inv.f i =
      F.map (singleObjXSelf c i X).inv := by
  change _ ≫ (component c i F X i).inv = _
  simp only [component, dif_pos rfl, Iso.trans_inv, Functor.mapIso_inv,
    Iso.symm_inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The comparison is natural for actual coefficient-object morphisms. -/
@[reassoc]
theorem iso_hom_naturality {X Y : C} (a : X ⟶ Y) :
    (F.mapHomologicalComplex c).map ((single C c i).map a) ≫ (iso c i F Y).hom =
      (iso c i F X).hom ≫ (single D c i).map (F.map a) := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = i
  · subst n
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    apply (cancel_mono (singleObjXSelf c i (F.obj Y)).hom).1
    calc
      _ = F.map (((single C c i).map a).f i) ≫ F.map (singleObjXSelf c i Y).hom := by
        rw [Category.assoc, iso_hom_f_self]
      _ = F.map (singleObjXSelf c i X).hom ≫ F.map a := by
        rw [← F.map_comp, single_map_f_self]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, F.map_comp]
      _ = _ := by
        simp only [Category.assoc, single_map_f_self, Iso.inv_hom_id,
          Category.comp_id, iso_hom_f_self_assoc]
  · exact (isZero_single_obj_X c i (F.obj Y) n hn).eq_of_tgt _ _

/-- Coefficients commute naturally with the original native single functor. -/
def natIso : single C c i ⋙ F.mapHomologicalComplex c ≅ F ⋙ single D c i :=
  NatIso.ofComponents (iso c i F) (fun a => iso_hom_naturality c i F a)

@[simp]
theorem natIso_hom_app (X : C) : (natIso c i F).hom.app X = (iso c i F X).hom := rfl

end HomologicalComplex.SingleCoefficient
