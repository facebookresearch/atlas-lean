/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductSection
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
The Boolean flip permutes two order-three tuples. The chosen joint sections assemble a
section of the original carrier map. Repeating one label with two identity observations
instead cannot lift two distinct tuples, although each observation lifts on its own.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleIndexedProductSectionTests

open HigherTupleIndexedProductFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev perm := Bool.not
private abbrev rings (_ : Bool) := CommRingObjCat.mk Z
private abbrev identity (_ : Bool) : CommRingObjCat.mk Z ⟶ CommRingObjCat.mk Z := 𝟙 _
private abbrev occurrence (i : Bool) := {j : Bool // perm j = i}
private abbrev block (i : Bool) (_ : occurrence i) := D Z
private abbrev picked (i : Bool) : occurrence i := ⟨!i, Bool.not_not i⟩
private theorem sameOccurrence (i : Bool) (j : occurrence i) : picked i = j :=
  Subtype.ext (by simpa only [Bool.not_not] using (congrArg Bool.not j.property).symm)
private abbrev sourceIso : D P ≅ ∏ᶜ Sources := indexedProductRingIso 3 2 p hp
private abbrev carrier := indexedRingFactorMap id (fun j ↦ p (perm j) ≫ identity j) p hp

private def localSection (i : Bool) :
    SplitEpi (indexedTupleJointMap (R := rings) (S := rings) perm identity 3 2 i) where
  section_ := Pi.π (block i) (picked i)
  id := by
    apply Pi.hom_ext
    intro j
    simp only [indexedTupleJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      map_id, Category.id_comp, Category.comp_id]
    rw [sameOccurrence i j]

private abbrev sections (i : Bool) (_ : ∃ j, perm j = i) := localSection i
private abbrev assembled : SplitEpi (map 3 2 carrier) :=
  indexedTupleFactorSection (R := rings) (S := rings) perm identity 3 2 p p hp hp sections

private theorem chosen_component (i : Bool) :
    (sectionPoints (R := rings) perm identity 3 2 p hp sections i).val = map 3 2 (p (!i)) := by
  unfold sectionPoints
  dsimp only
  rw [dite_eq_left (show ∃ j, perm j = i from ⟨!i, Bool.not_not i⟩)]
  exact Pi.lift_comp_π (fun j : occurrence i ↦ map 3 2 (p j.val)) (picked i)

private theorem assembled_formula : assembled.section_ =
    Pi.lift (fun i ↦ (sectionPoints (R := rings) perm identity 3 2 p hp sections i).val) ≫
      sourceIso.inv := by
  let x := sectionPoints (R := rings) perm identity 3 2 p hp sections
  have hx := selectedCarrierTupleFiberEquiv_symm_apply (R := rings) (S := rings)
    perm identity 3 2 p p hp hp (𝟙 (D P)) x
  exact hx

private theorem source_coordinate (i : Bool) (c : Fin 2) :
    assembled.section_ ≫ coord P 3 2 c ≫ (p i).hom = coord P 3 2 c ≫ (p (!i)).hom := by
  rw [assembled_formula, Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc]
  rw [chosen_component, map_coord 3 2 (p (!i))]

private theorem source_read (i : Bool) (c : Fin 2) :
    (point false ≫ assembled.section_ ≫ coord P 3 2 c ≫ (p i).hom) PUnit.unit =
      values false (!i) c := by
  rw [source_coordinate, point, lift_coord_assoc]
  rfl

private theorem carrier_read (j : Bool) (c : Fin 2) :
    (point false ≫ assembled.section_ ≫ map 3 2 carrier ≫ coord P 3 2 c ≫
      (p j).hom) PUnit.unit = values false j c := by
  rw [map_coord_assoc 3 2 carrier]
  change (point false ≫ assembled.section_ ≫ coord P 3 2 c ≫
    Fan.IsLimit.lift hp (fun j ↦ (p (perm j) ≫ identity j).hom) ≫
      (Fan.mk (P : Type) (fun j ↦ (p j).hom)).proj j) PUnit.unit = _
  rw [Fan.IsLimit.fac]
  change (point false ≫ assembled.section_ ≫ coord P 3 2 c ≫ (p (!j)).hom) PUnit.unit = _
  rw [source_read, Bool.not_not]

example : (point false ≫ assembled.section_ ≫ coord P 3 2 0 ≫ (p false).hom) PUnit.unit = 72 ∧
    (point false ≫ assembled.section_ ≫ coord P 3 2 1 ≫ (p true).hom) PUnit.unit = 536 := by
  rw [source_read false 0, source_read true 1]
  decide

example : (point false ≫ assembled.section_ ≫ map 3 2 carrier ≫ coord P 3 2 0 ≫
      (p false).hom) PUnit.unit = 40 ∧
    (point false ≫ assembled.section_ ≫ map 3 2 carrier ≫ coord P 3 2 1 ≫
      (p true).hom) PUnit.unit = 24 := by
  rw [carrier_read false 0, carrier_read true 1]
  decide

example : IsSplitEpi (map 3 2 carrier) :=
  (isSplitEpi_indexedTupleFactorMap_iff (R := rings) (S := rings)
    perm identity 3 2 p p hp hp).2 (fun i h ↦ IsSplitEpi.mk' (sections i h))

private abbrev repeatLabel (_ : Bool) := false
private abbrev repeated :=
  indexedTupleJointMap (R := rings) (S := rings) repeatLabel identity 3 2 false
private abbrev group (_ : {j : Bool // repeatLabel j = false}) := D Z
private def target : T ⟶ ∏ᶜ group := Pi.lift fun j ↦ factorPoint false j.val

private theorem repeatedProj (j : Bool) :
    repeated ≫ Pi.π group ⟨j, rfl⟩ = 𝟙 (D Z) := by
  simp only [indexedTupleJointMap, Pi.lift_comp_π, eqToHom_refl, map_id, Category.id_comp]

example (j : Bool) : ∃ x : T ⟶ D Z, x ≫ repeated ≫ Pi.π group ⟨j, rfl⟩ =
    target ≫ Pi.π group ⟨j, rfl⟩ := by
  refine ⟨factorPoint false j, ?_⟩
  rw [repeatedProj j, Category.comp_id, target, Pi.lift_comp_π]

example : ¬ ∃ x : T ⟶ D Z, x ≫ repeated = target := by
  rintro ⟨x, e⟩
  have read (j : Bool) : x = factorPoint false j := by
    have h := congrArg (fun m ↦ m ≫ Pi.π group ⟨j, rfl⟩) e
    rw [Category.assoc, repeatedProj j, Category.comp_id, target, Pi.lift_comp_π] at h
    exact h
  have h := congrArg (fun m : T ⟶ D Z ↦ (m ≫ coord Z 3 2 0) PUnit.unit)
    ((read false).symm.trans (read true))
  simp only [factorPoint, lift_coord] at h
  exact (by decide : values false false 0 ≠ values false true 0) h

end HigherTupleIndexedProductSectionTests
