/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Sites.LeftExact
import MathlibExt.CategoryTheory.Sites.ConnectedSheafifiedRepresentables

/-! # Tests for connected components of sheafified representables -/

namespace CategoryTheory.ConnectedSheafifiedRepresentablesTests

open Limits Opposite

private def zeroArrow (X : ℕ) : (0 : ℕ) ⟶ X := homOfLE (Nat.zero_le X)

private def atomicNat : GrothendieckTopology ℕ :=
  GrothendieckTopology.atomic fun left right ↦
    ⟨0, zeroArrow _, zeroArrow _, Subsingleton.elim (zeroArrow _ ≫ left) (zeroArrow _ ≫ right)⟩

private instance : atomicNat.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hcover
    obtain ⟨Y, f, hf⟩ := hcover
    have hz : S (zeroArrow X) := by
      have hcomp : zeroArrow Y ≫ f = zeroArrow X := Subsingleton.elim _ _
      rw [← hcomp]
      exact S.downward_closed hf (zeroArrow Y)
    let anchor := S.arrows.categoryMk (zeroArrow X) hz
    apply isConnected_of_isInitial (x := anchor)
    refine IsInitial.ofUniqueHom (fun arrow ↦ ⟨Over.homMk (zeroArrow arrow.obj.left)
      (Subsingleton.elim _ _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

private abbrev representable (X : ℕ) := uliftYoneda.{0}.obj X

private def zeroSieve : Sieve (1 : ℕ) where
  arrows Y _ := Y ≤ 0
  downward_closed hf g := (leOfHom g).trans hf

-- The representable at zero is not a sheaf: the empty value at one cannot amalgamate
-- the unique matching family on the covering sieve of arrows from zero.
example : ¬ Presheaf.IsSheaf atomicNat (representable 0) := by
  intro h
  let values : zeroSieve.arrows.FamilyOfElements (representable 0) := fun _ _ hf ↦ ⟨homOfLE hf⟩
  have matching : values.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ comm
    exact ULift.ext (@Subsingleton.elim (Z ⟶ (0 : ℕ)) inferInstance _ _)
  have covering : zeroSieve ∈ atomicNat 1 := ⟨0, zeroArrow 1, le_rfl⟩
  obtain ⟨x, _, _⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp h zeroSieve covering values matching
  exact Nat.not_succ_le_zero 0 (leOfHom x.down)

private noncomputable def classFromArrow {U X : ℕ} (f : U ⟶ X) :
    colimit (sheafify atomicNat (representable X)) :=
  colimit.ι (sheafify atomicNat (representable X)) (op U)
    ((toSheafify atomicNat (representable X)).app (op U) (ULift.up f))

-- The forward map evaluates a class represented by the nonidentity site arrow.
example : (Sheaf.π₀SheafifiedUliftYonedaIso.{0, 0, 0} atomicNat).hom.app 1
    (classFromArrow (zeroArrow 1)) = PUnit.unit :=
  Sheaf.π₀SheafifiedUliftYonedaIso_hom_app_ι atomicNat 1 (op 0) _

-- The inverse gives the identity class over one. Restricting that identity along
-- zero to one gives exactly the class of the nonidentity arrow, by unit naturality.
example : (Sheaf.π₀SheafifiedUliftYonedaIso.{0, 0, 0} atomicNat).inv.app 1 PUnit.unit =
    classFromArrow (zeroArrow 1) := by
  rw [Sheaf.π₀SheafifiedUliftYonedaIso_inv_app_unit]
  let P := representable 1
  let f := zeroArrow 1
  let η := toSheafify atomicNat P
  let idOne : P.obj (op 1) := ULift.up (𝟙 (1 : ℕ))
  have h : (sheafify atomicNat P).map f.op (η.app (op 1) idOne) =
      η.app (op 0) (ULift.up f) := by
    have hn := congrArg (fun k : P.obj (op 1) ⟶ (sheafify atomicNat P).obj (op 0) ↦ k idOne)
      (η.naturality f.op).symm
    have hm : P.map f.op idOne = ULift.up f :=
      congrArg ULift.up (Category.comp_id f)
    exact hn.trans (congrArg (η.app (op 0)) hm)
  calc
    _ = colimit.ι (sheafify atomicNat P) (op 0)
        ((sheafify atomicNat P).map f.op (η.app (op 1) idOne)) :=
      (ConcreteCategory.congr_hom (colimit.w (sheafify atomicNat P) f.op) _).symm
    _ = _ := congrArg (colimit.ι (sheafify atomicNat P) (op 0)) h

-- Naturality in the representing object transports the inverse's chosen point along
-- the nonidentity arrow, from the identity class at zero to the identity class at one.
example :
    ((uliftYoneda.{0} ⋙ (presheafToSheaf atomicNat (Type 0) ⋙ Sheaf.π₀ atomicNat)).map
      (zeroArrow 1)) (classFromArrow (𝟙 (0 : ℕ))) = classFromArrow (𝟙 (1 : ℕ)) := by
  let comparison := Sheaf.π₀SheafifiedUliftYonedaIso.{0, 0, 0} atomicNat
  have h := ConcreteCategory.congr_hom (comparison.inv.naturality (zeroArrow 1)).symm PUnit.unit
  change (uliftYoneda.{0} ⋙ (presheafToSheaf atomicNat (Type 0) ⋙ Sheaf.π₀ atomicNat)).map
      (zeroArrow 1) (comparison.inv.app 0 PUnit.unit) = comparison.inv.app 1 PUnit.unit at h
  exact (congrArg _ (Sheaf.π₀SheafifiedUliftYonedaIso_inv_app_unit.{0, 0, 0} atomicNat 0)).symm.trans
    (h.trans (Sheaf.π₀SheafifiedUliftYonedaIso_inv_app_unit.{0, 0, 0} atomicNat 1))

end CategoryTheory.ConnectedSheafifiedRepresentablesTests
