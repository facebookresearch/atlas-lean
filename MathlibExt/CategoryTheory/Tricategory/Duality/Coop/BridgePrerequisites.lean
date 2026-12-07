/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.NaturalityBridges
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.SquareTensor
import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence

set_option linter.style.setOption false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

/-!
# `T^{coop}` bridge prerequisites

Helpers for `Coop` bridge prerequisites.

-/

@[expose] public section

namespace CategoryTheory
namespace TriDual
namespace Coop

open CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData
open CategoryTheory.TriDual
open Bicategory
open Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

private abbrev CoopHomProbe {a b : B} (f0 f1 : a ⟶ b) :=
  @Quiver.Hom ((of a : Coop B) ⟶ of b)
    (@_root_.CategoryTheory.Coop.categoryStruct ((a : B) ⟶ b) _).toQuiver f0 f1

private noncomputable abbrev CoopCellCategoryProbe {a b : B} (f g : a ⟶ b) :=
  @Bicategory.homCategory ((of a : Coop B) ⟶ of b)
    (@TricategoryStruct.homBicategory (Coop B)
      (TriDual.Coop.tricategoryData (B := B)).toTricategoryStruct (of a) (of b)) f g

def lUnitInvNaturalityIso
    {a b : B} {f0 f1 : a ⟶ b} (u : f1 ⟶ f0) :
    u ≫ lUnit₂Inv f0 ≅ lUnit₂Inv f1 ≫ (𝟙 a ◁ₜ u) :=
  ((TricategoryData.leftUnitor (B := B) (a := a) (b := b)).inv).naturality u

private noncomputable def lUnitEquivCoopProbe' {a c : B} :=
  Pseudofunctor.equivalenceCoop
    (TricategoryData.leftUnitor (B := B) (a := a) (b := c)).symm'

private theorem transport₁_hom_naturality_inv_aux
    {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
    {P P' Q : Pseudofunctor A D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ E : Bicategory.Equivalence P Q).hom.naturality f).inv
      ((E.hom.naturality f).inv) := by
  subst hp
  rfl

/-- Inverse analogue of `lUnitNat_coop_hom`: `HEq` of `CategoryTheory.Coop.homIso`
applied to the inverse of `TricategoryData.lUnitNat` in `Coop B` with the
inverse of `((leftUnitor B).inv.naturality u)`. -/
theorem lUnitNat_coop_inv {a b : B} {f0 f1 : a ⟶ b} (u : f1 ⟶ f0) :
    HEq
      (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
        (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
          (a := of a) (b := of b) (f := f0) (f' := f1) u)).inv
      (lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u).inv := by
  unfold TricategoryData.lUnitNat
  have h_transport : HEq
      ((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality u)
      ((lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _).hom.naturality u) :=
    Pseudofunctor.transport₁_hom_naturality (hp := unitL_coop (B := B) (a := a) (b := b))
      (E := (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)) (f := u)
  have h_homIso : HEq
      ((_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
        ((unitL_coop (B := B) (a := a) (b := b) ▸
          (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
            Bicategory.Equivalence _ _)).hom.naturality
          u)).inv)
      (((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality
          u).inv) :=
    HEq.rfl
  have h_transport_inv : HEq
      (((unitL_coop (B := B) (a := a) (b := b) ▸
        (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)).hom.naturality
          u).inv)
      (((lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _).hom.naturality
          u).inv) := by
    have _hPrim := h_transport
    exact transport₁_hom_naturality_inv_aux
      (hp := unitL_coop (B := B) (a := a) (b := b))
      (E := (lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _)) (f := u)
  have h_coop : HEq
      (((lUnitEquivCoopProbe' (B := B) (a := a) (c := b) :
          Bicategory.Equivalence _ _).hom.naturality
          u).inv)
      ((lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u).inv) := by
    unfold lUnitEquivCoopProbe' lUnitInvNaturalityIso
    rfl
  exact h_homIso.trans (h_transport_inv.trans h_coop)

private theorem comp_map₂_prod_heq {a b c : B}
  {W₀ W₁ : a ⟶ b} {V₀ V₁ : b ⟶ c}
  {X₀ X₁ X₀' X₁' : W₀ ⟶ W₁} (hX₀ : X₀ = X₀') (hX₁ : X₁ = X₁')
  {Y₀ Y₁ Y₀' Y₁' : V₀ ⟶ V₁} (hY₀ : Y₀ = Y₀') (hY₁ : Y₁ = Y₁')
  {f : X₀ ⟶ X₁} {f' : X₀' ⟶ X₁'} (hf : HEq f f')
  {g : Y₀ ⟶ Y₁} {g' : Y₀' ⟶ Y₁'} (hg : HEq g g') :
  HEq
      ((TricategoryStruct.comp' (B := B) (a := a) (b := b) (c := c)).map₂
        (a := (W₀, V₀)) (b := (W₁, V₁)) (f := (X₀, Y₀)) (g := (X₁, Y₁))
        (Prod.mkHom f g : (X₀, Y₀) ⟶ (X₁, Y₁)))
      ((TricategoryStruct.comp' (B := B) (a := a) (b := b) (c := c)).map₂
        (a := (W₀, V₀)) (b := (W₁, V₁)) (f := (X₀', Y₀')) (g := (X₁', Y₁'))
        (Prod.mkHom f' g' : (X₀', Y₀') ⟶ (X₁', Y₁'))) := by
  subst X₀'
  subst X₁'
  subst Y₀'
  subst Y₁'
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Hom-only specialization for `squareTensorRight` in the left-unitor `Coop`
case. Unfolds `squareTensorRight` into its three packets
`mapComp⁻¹ ≫ map₂Iso (s.prod _) ≫ mapComp` and applies
`CategoryTheory.Coop.groupedPasting₃_heq` from `Coherence.lean`.
Outer `mapComp` packets are `rfl`/`heq_of_eq Category.assoc`, middle
`map₂Iso` packet is driven by `lUnitNat_coop_hom`. `u2` is shared. -/
theorem squareTensorRight_lUnitNat_coop_heq {a b c : B} {f0 f1 : a ⟶ b} {g0 g1 : b ⟶ c}
    (u1 : f1 ⟶ f0) (u2 : g1 ⟶ g0) :
    HEq
      (TricategoryStruct.squareTensorRight (B := B)
        (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
          (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
            (a := of a) (b := of b) (f := f0) (f' := f1) u1)) u2).hom
      (TricategoryStruct.squareTensorRight (B := B)
        (lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u1) u2).hom := by
  unfold TricategoryStruct.squareTensorRight
  apply CategoryTheory.Coop.groupedPasting₃_heq
  · dsimp only [_root_.CategoryTheory.Coop.toB]
    rw [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f0]
    rfl
  · dsimp only [_root_.CategoryTheory.Coop.toB]
    rw [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f0]
    rfl
  · dsimp only [_root_.CategoryTheory.Coop.toB]
    rw [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f1]
    rfl
  · dsimp only [_root_.CategoryTheory.Coop.toB]
    rw [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f1]
    rfl
  · dsimp only [_root_.CategoryTheory.Coop.toB]
    rw [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f0]
    exact HEq.rfl
  · have hs : HEq
          (_root_.CategoryTheory.Coop.homIso (X := ((a : B) ⟶ b))
            (@TricategoryData.lUnitNat (Coop B) Coop.tricategoryData
              (a := of a) (b := of b) (f := f0) (f' := f1) u1)).hom
          (lUnitInvNaturalityIso (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) u1).hom :=
        TriDual.Coop.lUnitNat_coop_hom (B := B) (a := a) (b := b) (f0 := f0) (f1 := f1) (u := u1)
    simp only [CategoryTheory.PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    apply comp_map₂_prod_heq (B := B)
    · rw! (castMode := .all) [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f0]
      dsimp only [_root_.CategoryTheory.Coop.toB]
      rfl
    · rw! (castMode := .all) [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f1]
      dsimp only [_root_.CategoryTheory.Coop.toB]
      rfl
    · rfl
    · rfl
    · exact hs
    · exact HEq.rfl
  · rw! (castMode := .all) [TriDual.Coop.lUnit₂_coop (B := B) (a := a) (b := b) f1]
    dsimp only [_root_.CategoryTheory.Coop.toB]
    exact HEq.rfl

end Coop
end TriDual
end CategoryTheory
