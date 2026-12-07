/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Tricategory.Endomorphism.Cells

/-!
# Ordinary clients of endomorphism restriction and delooping

These clients use each stage at its stated hypotheses. They check chronological
composition, three-cell action, the chosen adjoint equivalences, all four
modification naturalities, and both whole-record round trips. Delooping uses
only local instances, with an object universe independent of the cell universes.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory.Endomorphism
open scoped CategoryTheory.TricategoryStruct
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe x w v u u'

namespace CategoryTheory.Tricategory.EndomorphismTest

section Structure

variable {T : Type u} [TricategoryStruct.{x, w, v, u} T] (a : T)

example : MonoidalBicategoryStruct.{x, w, v} (a ⟶ a) := endomorphismStruct a

example (f g : a ⟶ a) :
    (endomorphismStruct a).tensor.obj (f, g) = f ≫ g :=
  endomorphismStruct_tensor_obj a f g

example {f f' g g' : a ⟶ a} (η : f ⟶ f') (θ : g ⟶ g') :
    (endomorphismStruct a).tensor.map (X := (f, g)) (Y := (f', g')) (η, θ) =
      TricategoryStruct.tensor₂ (B := T) η θ :=
  endomorphismStruct_tensor_map a η θ

example {f f' g g' : a ⟶ a} {η η' : f ⟶ f'} {θ θ' : g ⟶ g'}
    (Γ : η ⟶ η') (Δ : θ ⟶ θ') :
    (endomorphismStruct a).tensor.map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).map₂
        (a := (f, g)) (b := (f', g')) (f := (η, θ)) (g := (η', θ')) (Γ, Δ) :=
  endomorphismStruct_tensor_map₂ a Γ Δ

example (f g : a ⟶ a) :
    (endomorphismStruct a).tensor.mapId (f, g) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).mapId (f, g) :=
  endomorphismStruct_tensor_mapId a f g

example {f₀ f₁ f₂ g₀ g₁ g₂ : a ⟶ a}
    (η₀ : f₀ ⟶ f₁) (η₁ : f₁ ⟶ f₂) (θ₀ : g₀ ⟶ g₁) (θ₁ : g₁ ⟶ g₂) :
    (endomorphismStruct a).tensor.mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) =
      (TricategoryStruct.comp' (B := T) (a := a) (b := a) (c := a)).mapComp
        (a := (f₀, g₀)) (b := (f₁, g₁)) (c := (f₂, g₂)) (η₀, θ₀) (η₁, θ₁) :=
  endomorphismStruct_tensor_mapComp a η₀ η₁ θ₀ θ₁

example :
    letI : MonoidalBicategoryStruct.{x, w, v} (a ⟶ a) := endomorphismStruct a
    (deloopStruct (a ⟶ a) : TricategoryStruct.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackStruct (fun _ : PUnit.{u' + 1} => a) :=
  deloopStruct_endomorphismStruct a

end Structure

section ChosenData

variable {T : Type u} [TricategoryData.{x, w, v, u} T] (a : T)

example : MonoidalBicategoryData.{x, w, v} (a ⟶ a) := endomorphismData a

example (f g h : a ⟶ a) :
    (endomorphismData a).assoc.hom.app (f, g, h) =
      TricategoryData.assoc₂ (B := T) f g h :=
  endomorphismData_assoc_app a f g h

example (f : a ⟶ a) :
    (endomorphismData a).lUnitor.inv.app f = TricategoryData.lUnit₂Inv (B := T) f :=
  endomorphismData_lUnitor_inv_app a f

example (f : a ⟶ a) :
    (endomorphismData a).rUnitor.inv.app f = TricategoryData.rUnit₂Inv (B := T) f :=
  endomorphismData_rUnitor_inv_app a f

example :
    (endomorphismData a).assoc.unit =
      (TricategoryData.associator (B := T) (a := a) (b := a) (c := a) (d := a)).unit :=
  endomorphismData_assoc_unit a

example :
    (endomorphismData a).lUnitor.counit =
      (TricategoryData.leftUnitor (B := T) (a := a) (b := a)).counit :=
  endomorphismData_lUnitor_counit a

example :
    (endomorphismData a).rUnitor.counit =
      (TricategoryData.rightUnitor (B := T) (a := a) (b := a)).counit :=
  endomorphismData_rUnitor_counit a

example :
    letI : MonoidalBicategoryData.{x, w, v} (a ⟶ a) := endomorphismData a
    (deloopData (a ⟶ a) : TricategoryData.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackData (fun _ : PUnit.{u' + 1} => a) :=
  deloopData_endomorphismData a

end ChosenData

section ModificationCells

variable {T : Type u} [TricategoryCells.{x, w, v, u} T] (a : T)

local instance : MonoidalBicategoryCells.{x, w, v} (a ⟶ a) := endomorphismCells a

example (f g h i : a ⟶ a) :
    TricategoryData.pentSrc (B := T) f g h i ≅
      TricategoryData.pentTgt (B := T) f g h i :=
  MonoidalBicategoryCells.pentagonator f g h i

example (f g : a ⟶ a) :
    TricategoryData.unitSrc (B := T) f g ≅ 𝟙 (f ≫ g) :=
  MonoidalBicategoryCells.unitor f g

example (f g : a ⟶ a) :
    TricategoryData.lUnitSrc (B := T) f g ≅ TricategoryData.lUnitTgt (B := T) f g :=
  MonoidalBicategoryCells.leftUnitorComp f g

example (f g : a ⟶ a) :
    TricategoryData.rUnitSrc (B := T) f g ≅ TricategoryData.rUnitTgt (B := T) f g :=
  MonoidalBicategoryCells.rightUnitorComp f g

example {f f' g g' h h' i i' : a ⟶ a}
    (η : f ⟶ f') (θ : g ⟶ g') (ζ : h ⟶ h') (κ : i ⟶ i') :
    (((η ⊗ₜ θ) ⊗ₜ ζ) ⊗ₜ κ) ◁ (TricategoryCells.pentagonator f' g' h' i').hom ≫
        TricategoryData.pentTgtNat η θ ζ κ =
      TricategoryData.pentSrcNat η θ ζ κ ≫
        (TricategoryCells.pentagonator f g h i).hom ▷ (η ⊗ₜ (θ ⊗ₜ (ζ ⊗ₜ κ))) :=
  MonoidalBicategoryCells.pentagonator_naturality η θ ζ κ

example {f f' g g' : a ⟶ a} (η : f ⟶ f') (θ : g ⟶ g') :
    (η ⊗ₜ θ) ◁ (TricategoryCells.unitor f' g').hom ≫
        TricategoryData.unitTgtNat η θ =
      TricategoryData.unitSrcNat η θ ≫ (TricategoryCells.unitor f g).hom ▷ (η ⊗ₜ θ) :=
  MonoidalBicategoryCells.unitor_naturality η θ

example {f f' g g' : a ⟶ a} (η : f ⟶ f') (θ : g ⟶ g') :
    ((𝟙 a ◁ₜ η) ⊗ₜ θ) ◁ (TricategoryCells.leftUnitorComp f' g').hom ≫
        TricategoryData.lUnitTgtNat η θ =
      TricategoryData.lUnitSrcNat η θ ≫
        (TricategoryCells.leftUnitorComp f g).hom ▷ (η ⊗ₜ θ) :=
  MonoidalBicategoryCells.leftUnitorComp_naturality η θ

example {f f' g g' : a ⟶ a} (η : f ⟶ f') (θ : g ⟶ g') :
    (η ⊗ₜ θ) ◁ (TricategoryCells.rightUnitorComp f' g').hom ≫
        TricategoryData.rUnitTgtNat η θ =
      TricategoryData.rUnitSrcNat η θ ≫
        (TricategoryCells.rightUnitorComp f g).hom ▷ (η ⊗ₜ (θ ▷ₜ 𝟙 a)) :=
  MonoidalBicategoryCells.rightUnitorComp_naturality η θ

example (f g h i : a ⟶ a) :
    ((endomorphismCells a).pentagonator f g h i).inv =
      (TricategoryCells.pentagonator f g h i).inv :=
  endomorphismCells_pentagonator_inv a f g h i

example :
    letI : MonoidalBicategoryCells.{x, w, v} (a ⟶ a) := endomorphismCells a
    (deloopCells (a ⟶ a) : TricategoryCells.{x, w, v, u'} PUnit.{u' + 1}) =
      pullbackCells (fun _ : PUnit.{u' + 1} => a) :=
  deloopCells_endomorphismCells a

end ModificationCells

section ObjectPullback

variable {T : Type u} [TricategoryCells.{x, w, v, u} T]
variable {S : Type u'} (F : S → T) (p q : S)

example :
    letI : TricategoryStruct.{x, w, v, u'} S := pullbackStruct F
    (p ⟶ q) ⥤ᵖ (F p ⟶ F q) :=
  pullbackHom F p q

example {f g : F p ⟶ F q} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    (pullbackHom F p q).map₂ (a := f) (b := g) (f := η) (g := θ) Γ = Γ :=
  pullbackHom_map₂ F p q Γ

example : (pullbackCells F).toTricategoryData = pullbackData F := rfl

example {r s t : S} (f : F p ⟶ F q) (g : F q ⟶ F r)
    (h : F r ⟶ F s) (i : F s ⟶ F t) :
    (pullbackCells F).pentagonator (a := p) (b := q) (c := r) (d := s) (e := t)
        f g h i = TricategoryCells.pentagonator f g h i := rfl

end ObjectPullback

section WholeDeloopingRoundTrips

variable (M : Type v) [Bicategory.{x, w} M]

example [m : MonoidalBicategoryStruct.{x, w, v} M] :
    letI : TricategoryStruct.{x, w, v, u} PUnit.{u + 1} := deloopStruct M
    endomorphismStruct (PUnit.unit : PUnit.{u + 1}) = m :=
  endomorphismStruct_deloopStruct M

example [m : MonoidalBicategoryData.{x, w, v} M] :
    letI : TricategoryData.{x, w, v, u} PUnit.{u + 1} := deloopData M
    endomorphismData (PUnit.unit : PUnit.{u + 1}) = m :=
  endomorphismData_deloopData M

example [m : MonoidalBicategoryCells.{x, w, v} M] :
    letI : TricategoryCells.{x, w, v, u} PUnit.{u + 1} := deloopCells M
    endomorphismCells (PUnit.unit : PUnit.{u + 1}) = m :=
  endomorphismCells_deloopCells M

example [m : MonoidalBicategoryCells.{x, w, v} M]
    (p q r s t : PUnit.{u + 1}) (f g h i : M) :
    ((deloopCells M : TricategoryCells.{x, w, v, u} PUnit.{u + 1}).pentagonator
        (a := p) (b := q) (c := r) (d := s) (e := t) f g h i).inv =
      (m.pentagonator f g h i).inv :=
  deloopCells_pentagonator_inv M p q r s t f g h i

end WholeDeloopingRoundTrips

end CategoryTheory.Tricategory.EndomorphismTest
