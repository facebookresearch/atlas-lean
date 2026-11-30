/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.HomologicalComplex.InjectiveCofree
import MathlibExt.Algebra.Homology.CochainComplex.PositiveEffacement
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.Rat.Defs

/-!
# Actual rational cofree coordinates and positive effacement

The cofree complex has two rational coordinates in every integer degree. Its differential
sends the second unit to the first unit, while the map from a zero-differential rational
complex uses the first coordinate. Coefficient maps and the Hom bijection have real
nonzero values. Rational injectivity is earned from the native semisimple-module theorem.
A nonzero class in H¹(ℚ[1]) is killed by the monic identity-cofiber effacement map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace InjectiveCofreeEffacementTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev c := ComplexShape.up ℤ
private abbrev I (_ : ℤ) : C := Q

private theorem outgoing (i : ℤ) : c.Rel i (c.next i) := by
  change i + 1 = c.next i
  exact (c.next_eq' (show c.Rel i (i + 1) from rfl)).symm

private abbrev K : CochainComplex C ℤ where
  X _ := Q
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private abbrev D := HomologicalComplex.injectiveCofree (c := c) I
private abbrev η := HomologicalComplex.injectiveCofreeHom K I (fun _ => 𝟙 Q)
private abbrev e := HomologicalComplex.injectiveCofreeHomEquiv K I outgoing
private abbrev t : Q ⟶ Q := 3 • 𝟙 Q
private abbrev T := HomologicalComplex.injectiveCofreeMap (c := c) (fun _ => t)

private instance : Module.Injective ℚ ℚ := Module.injective_of_isSemisimpleRing ℚ ℚ
private instance : Injective Q := Module.injective_object_of_injective_module ℚ ℚ
private instance : ∀ i : ℤ, Injective (I i) := fun _ => inferInstance

example : Injective D := HomologicalComplex.injectiveCofree_injective I outgoing

example : Mono η := HomologicalComplex.injectiveCofreeHom_mono K I (fun _ => 𝟙 Q)

example : EnoughInjectives (CochainComplex C ℤ) :=
  HomologicalComplex.enoughInjectives_of_rel_next outgoing

example : (η.f 0 ≫ (biprod.fst : D.X 0 ⟶ Q)).hom (1 : ℚ) = 1 := by
  have h := HomologicalComplex.injectiveCofreeHom_fst K I (fun _ => 𝟙 Q) 0
  exact congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h

example : (η.f 0 ≫ (biprod.snd : D.X 0 ⟶ Q)).hom (1 : ℚ) = 0 := by
  have h := HomologicalComplex.injectiveCofreeHom_snd K I (fun _ => 𝟙 Q) 0
  have hd : K.d 0 (c.next 0) = 0 := rfl
  have hz : K.d 0 (c.next 0) ≫ 𝟙 Q = 0 := by
    rw [hd]
    exact CategoryTheory.Limits.zero_comp
  have he : η.f 0 ≫ (biprod.snd : D.X 0 ⟶ Q) = 0 := h.trans hz
  rw [he]
  rfl

example : e η 0 = 𝟙 Q :=
  HomologicalComplex.injectiveCofreeHom_fst K I (fun _ => 𝟙 Q) 0

example : e.symm (fun _ => 𝟙 Q) = η := rfl

private theorem differential_coordinate :
    (biprod.inr : Q ⟶ D.X 0) ≫ D.d 0 1 ≫ (biprod.fst : D.X 1 ⟶ Q) = 𝟙 Q := by
  let i : Q ⟶ D.X 0 := biprod.inr
  let s : D.X 0 ⟶ Q := biprod.snd
  let j : Q ⟶ D.X 1 := biprod.inl
  let p : D.X 1 ⟶ Q := biprod.fst
  have hd : D.d 0 1 = s ≫ j := by
    have h := HomologicalComplex.injectiveCofree_d I (show c.Rel 0 1 from rfl)
    have ht : eqToHom (congrArg I (c.next_eq' (show c.Rel 0 1 from rfl))) = 𝟙 Q := rfl
    change D.d 0 1 = s ≫ eqToHom (congrArg I
      (c.next_eq' (show c.Rel 0 1 from rfl))) ≫ j at h
    exact h.trans (by simp only [ht, Category.id_comp, Category.comp_id])
  have hi : i ≫ s = 𝟙 Q := biprod.inr_snd
  have hj : j ≫ p = 𝟙 Q := biprod.inl_fst
  change (i ≫ D.d 0 1) ≫ p = 𝟙 Q
  rw [hd]
  calc
    (i ≫ (s ≫ j)) ≫ p = (i ≫ s) ≫ (j ≫ p) :=
      (Category.assoc i (s ≫ j) p).trans
        ((congrArg (fun t => i ≫ t) (Category.assoc s j p)).trans
          (Category.assoc i s (j ≫ p)).symm)
    _ = 𝟙 Q := by rw [hi, hj, Category.id_comp]

example : ((biprod.inr : Q ⟶ D.X 0) ≫ D.d 0 1 ≫
    (biprod.fst : D.X 1 ⟶ Q)).hom (1 : ℚ) = 1 := by
  exact ConcreteCategory.congr_hom differential_coordinate (1 : ℚ)

example : D.d 0 1 ≠ 0 := by
  intro h
  let i : Q ⟶ D.X 0 := biprod.inr
  let p : D.X 1 ⟶ Q := biprod.fst
  have he : i ≫ D.d 0 1 ≫ p = 𝟙 Q := differential_coordinate
  have hz : i ≫ D.d 0 1 ≫ p = 0 := by
    have h' := congrArg (fun d : D.X 0 ⟶ D.X 1 => i ≫ d ≫ p) h
    exact h'.trans (by rw [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp])
  have hx := ConcreteCategory.congr_hom (hz.symm.trans he) (1 : ℚ)
  change (0 : ℚ) = 1 at hx
  exact (by decide : (0 : ℚ) ≠ 1) hx

example : η ≫ T = HomologicalComplex.injectiveCofreeHom K I (fun _ => t) := by
  have h := HomologicalComplex.injectiveCofreeHom_naturality K outgoing (fun _ => 𝟙 Q)
    (fun _ => t)
  simpa only [Category.id_comp] using h

private abbrev K₁ : CochainComplex C ℕ :=
  (HomologicalComplex.single C (ComplexShape.up ℕ) 1).obj Q
private abbrev H₁ := HomologicalComplex.singleObjHomologySelfIso
  (ComplexShape.up ℕ) 1 Q
private abbrev unitClass : ↥(K₁.homology 1) := H₁.inv.hom (1 : ℚ)

example : unitClass ≠ 0 := by
  intro h
  have he : H₁.hom.hom unitClass = (1 : ℚ) := ModuleCat.hom_inv_apply H₁ (1 : ℚ)
  have hz := congrArg H₁.hom.hom h
  exact one_ne_zero (he.symm.trans (hz.trans H₁.hom.hom.map_zero))

example : Mono (CochainComplex.positiveEffacementMap K₁) :=
  CochainComplex.positiveEffacementMap_mono K₁

example : (HomologicalComplex.homologyMap (CochainComplex.positiveEffacementMap K₁) 1).hom
    unitClass = 0 := by
  have h := CochainComplex.positiveEffacementMap_homology_succ_eq_zero K₁ 0
  rw [h]
  rfl

example : (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 1).IsEffaceable :=
  CochainComplex.homologyFunctor_isEffaceable_succ 0

end InjectiveCofreeEffacementTests
