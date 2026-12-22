/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import MathlibExt.CategoryTheory.Sites.PointwiseSheafCoproducts

/-! # Tests for pointwise coproducts on connected covers -/

namespace CategoryTheory.PointwiseSheafCoproductsTests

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

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

private def coordinate (U : ℕᵒᵖ) : Bool ≃ Bool :=
  if U.unop = 0 then Equiv.refl Bool else flip

/-- Boolean sections, with opposite coordinates at positive objects and at zero. -/
private def twisted : ℕᵒᵖ ⥤ Type where
  obj _ := Bool
  map {U V} _ := TypeCat.ofHom (fun b ↦ (coordinate V).symm (coordinate U b))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro b
    exact Equiv.symm_apply_apply _ b
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro b
    dsimp
    rw [Equiv.apply_symm_apply]

private def twistedIso : twisted ≅ (Functor.const ℕᵒᵖ).obj Bool :=
  NatIso.ofComponents (fun U ↦ (coordinate U).toIso) (by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro b
    exact Equiv.apply_symm_apply _ _)

private def twistedSheaf : Sheaf atomicNat (Type 0) :=
  ⟨twisted, (Presheaf.isSheaf_of_iso_iff (J := atomicNat) twistedIso).mpr
    (isSheaf_const_obj atomicNat Bool)⟩

private def summands (_ : Bool) : Sheaf atomicNat (Type 0) := twistedSheaf

private def properCover : Sieve (2 : ℕ) where
  arrows Y _ := Y ≤ 1
  downward_closed hf g := (leOfHom g).trans hf

private def oneToTwo : (1 : ℕ) ⟶ 2 := homOfLE (by decide)
private theorem cover_mem : properCover ∈ atomicNat 2 := ⟨1, oneToTwo, le_rfl⟩

example : properCover ≠ ⊤ := by
  intro h
  have hin : properCover (𝟙 (2 : ℕ)) := h ▸ trivial
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hin

-- A matching family on this proper cover has tag true. Its value at the zero arrow differs
-- from its value at one, because the coordinates change under restriction.
private def matchingFamily : properCover.arrows.FamilyOfElements (Sheaf.pointwiseSumPresheaf
    summands) := fun U _ _ ↦ ⟨true, (coordinate (op U)).symm false⟩

private theorem matchingFamily_compatible : matchingFamily.Compatible := by
  intro U V W a b f g hf hg h
  change (⟨true, (coordinate (op W)).symm
      (coordinate (op U) ((coordinate (op U)).symm false))⟩ : Σ _ : Bool, Bool) =
    ⟨true, (coordinate (op W)).symm (coordinate (op V) ((coordinate (op V)).symm false))⟩
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def expected : (Sheaf.pointwiseSumPresheaf summands).obj (op 2) :=
  ⟨true, (coordinate (op 2)).symm false⟩

example (s : (Sheaf.pointwiseSumPresheaf summands).obj (op 2)) :
    matchingFamily.IsAmalgamation s ↔ s = expected := by
  have hex := (isSheaf_iff_isSheaf_of_type _ _).mp (Sheaf.isSheaf_pointwiseSumPresheaf summands)
    properCover cover_mem matchingFamily matchingFamily_compatible
  obtain ⟨t, _, unique⟩ := hex
  have he : matchingFamily.IsAmalgamation expected := by
    intro U f hf
    change (⟨true, (coordinate (op U)).symm
      (coordinate (op 2) ((coordinate (op 2)).symm false))⟩ : Σ _ : Bool, Bool) = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact ⟨fun hs ↦ (unique s hs).trans (unique expected he).symm,
    fun h ↦ h.symm ▸ he⟩

-- The nonidentity restriction of the actual inclusion flips the value but preserves its tag.
example : (Sheaf.pointwiseSum summands).obj.map (zeroArrow 2).op
    ((Sheaf.pointwiseSumι summands true).hom.app (op 2) true) = ⟨true, false⟩ := rfl

private def target : Sheaf atomicNat (Type 0) :=
  ⟨(Functor.const ℕᵒᵖ).obj Bool, isSheaf_const_obj atomicNat Bool⟩

private def decode (i : Bool) : summands i ⟶ target :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun b ↦ if i then coordinate U b else !(coordinate U b))
     naturality := by
       intro U V f
       apply ConcreteCategory.hom_ext
       intro b
       change (if i then coordinate V ((coordinate V).symm (coordinate U b))
           else !(coordinate V ((coordinate V).symm (coordinate U b)))) =
         (if i then coordinate U b else !(coordinate U b))
       rw [Equiv.apply_symm_apply] }⟩

private noncomputable def descend :=
  (Sheaf.pointwiseSumCofanIsColimit summands).desc (Cofan.mk target decode)

example : descend.hom.app (op 0) ((Sheaf.pointwiseSum summands).obj.map (zeroArrow 2).op
    ((Sheaf.pointwiseSumι summands true).hom.app (op 2) true)) = false :=
  Sheaf.pointwiseSumCofan_desc_apply summands decode (op 0) true false

example : descend.hom.app (op 2) ((Sheaf.pointwiseSumι summands false).hom.app (op 2) true) =
    true :=
  Sheaf.pointwiseSumCofan_desc_apply summands decode (op 2) false true

end CategoryTheory.PointwiseSheafCoproductsTests
