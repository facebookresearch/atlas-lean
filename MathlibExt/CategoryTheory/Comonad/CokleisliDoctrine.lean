/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Bicategory/Monad/Basic.lean` (Mathlib):
Copyright (c) 2025 Yuma Mizuno. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Yuma Mizuno
-/
module

public import MathlibExt.CategoryTheory.Comonad.CokleisliBaseChange
public import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreDoctrine

/-!
# Co-Kleisli semantics of comonads in `Cat`

For any bicategory `B`, `Bicategory.LaxTrans.ComonadBicat B` is the bicategory of oplax functors
from the trivial bicategory to `B` with lax transformations and modifications; its objects are the
comonads in `B` of Mathlib's `Bicategory.OplaxTrans.ComonadBicat B`. For `B = Cat`, evaluation of
a lax transformation gives a co-Kleisli comparison `ψ : F ⋙ H ⟶ G ⋙ F`, and evaluation of a
modification gives a compatible carrier transformation. Co-Kleisli semantics is a pseudofunctor
to `Cat` whose identity and composition constraints have identity components. It carries
bicategorical adjunctions to adjunctions of co-Kleisli transports. No invertibility of the
comparisons is required.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category

universe w₀ v₀ u₀ v u

/-- Comonads in a bicategory `B`, represented by oplax functors from the trivial bicategory
`LocallyDiscrete (Discrete PUnit)` to `B`. With `open scoped Bicategory.LaxTrans.ComonadBicat`,
1-morphisms are lax transformations and 2-morphisms are modifications. -/
def Bicategory.LaxTrans.ComonadBicat (B : Type u₀) [Bicategory.{w₀, v₀} B] :=
  OplaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) B

namespace Bicategory.LaxTrans.ComonadBicat

open scoped Oplax.LaxTrans Oplax.LaxTrans.OplaxFunctor

/-- The bicategory of comonads in `B` with lax transformations: identities and composites are
those of lax transformations, and whiskering, associators and unitors are those of
modifications. -/
scoped instance (B : Type u₀) [Bicategory.{w₀, v₀} B] : Bicategory (ComonadBicat B) :=
  inferInstanceAs (Bicategory (OplaxFunctor (LocallyDiscrete (Discrete PUnit.{1})) B))

/-- A comonad of `LaxTrans.ComonadBicat B` is the same oplax functor as an object of Mathlib's
`OplaxTrans.ComonadBicat B`. -/
abbrev toComonadBicat {B : Type u₀} [Bicategory.{w₀, v₀} B] (X : ComonadBicat B) :
    Bicategory.OplaxTrans.ComonadBicat B := X

/-- An ordinary comonad `G` on `C`, as an object of `LaxTrans.ComonadBicat Cat`: the oplax
functor `OplaxTrans.ComonadBicat.ofComonad C G`. -/
abbrev ofComonad (C : Type u) [Category.{v} C] (G : CategoryTheory.Comonad C) :
    ComonadBicat Cat.{v, u} :=
  Bicategory.OplaxTrans.ComonadBicat.ofComonad C G

end Bicategory.LaxTrans.ComonadBicat

namespace Comonad.CokleisliDoctrine

open scoped Bicategory.LaxTrans.ComonadBicat Oplax.LaxTrans

namespace OneCell

/-- The carrier functor of a lax transformation between comonads in `Cat` is its component at
the unique object. -/
abbrev carrier {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    X.toComonadBicat.obj ⥤ Y.toComonadBicat.obj :=
  (M.app ⟨⟨PUnit.unit⟩⟩).toFunctor

/-- Evaluation of a lax transformation gives `ψ : F ⋙ H ⟶ G ⋙ F`, satisfying
`ψ_A ≫ F(ε^G_A) = ε^H_(F A)` and `ψ_A ≫ F(δ^G_A) = δ^H_(F A) ≫ H(ψ_A) ≫ ψ_(G A)`. -/
def cokleisliBaseChange {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    CokleisliBaseChange X.toComonadBicat.comonad Y.toComonadBicat.comonad (carrier M) where
  comparison :=
    (M.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))).toNatTrans
  counit_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (M.naturality_id ⟨⟨PUnit.unit⟩⟩))
    exact h A
  comultiplication_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (M.naturality_comp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)))
    exact h A

/-- A lax transformation acts on co-Kleisli categories by `X ↦ F X` and
`f ↦ ψ_X ≫ F(f)`. -/
def functor {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    Cokleisli X.toComonadBicat.comonad ⥤ Cokleisli Y.toComonadBicat.comonad :=
  (cokleisliBaseChange M).functor

/-- An ordinary co-Kleisli comparison gives a lax transformation between the corresponding
comonads in `Cat`, with component `F` and naturality component `ψ`. -/
def ofCokleisliBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {G : Comonad C} {H : Comonad D} {F : C ⥤ D} (M : CokleisliBaseChange G H F) :
    Bicategory.LaxTrans.ComonadBicat.ofComonad C G ⟶
      Bicategory.LaxTrans.ComonadBicat.ofComonad D H where
  app _ := F.toCatHom
  naturality _ := M.comparison.toCatHom₂
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    ext A
    change M.comparison.app A ≫ F.map (𝟙 (G.obj A)) = 𝟙 (H.obj (F.obj A)) ≫ M.comparison.app A
    rw [F.map_id, Category.id_comp]
    exact Category.comp_id _
  naturality_id _ := by
    apply Cat.Hom₂.ext
    ext A
    change M.comparison.app A ≫ F.map (G.ε.app A) = H.ε.app (F.obj A) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact M.counit_app A
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext
    ext A
    change M.comparison.app A ≫ F.map (G.δ.app A) =
      H.δ.app (F.obj A) ≫ 𝟙 _ ≫ H.map (M.comparison.app A) ≫ 𝟙 _ ≫
        M.comparison.app (G.obj A) ≫ 𝟙 _
    simpa only [Category.id_comp, Category.comp_id, Functor.comp_obj] using
      M.comultiplication_app A

end OneCell

namespace TwoCell

/-- The carrier transformation of a modification is its component at the unique object. -/
abbrev carrier {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.carrier M ⟶ OneCell.carrier N := (α.as.app ⟨⟨PUnit.unit⟩⟩).toNatTrans

/-- Evaluation of a modification gives the square `H(α_A) ≫ N.ψ_A = M.ψ_A ≫ α_(G A)` for the
evaluated co-Kleisli comparisons. -/
def cokleisliTwoCell {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} {M N : X ⟶ Y}
    (α : M ⟶ N) :
    CokleisliBaseChange.TwoCell (OneCell.cokleisliBaseChange M) (OneCell.cokleisliBaseChange N)
      where
  carrier := carrier α
  compatibility_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (α.as.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))))
    exact h A

/-- A modification acts on co-Kleisli transports with component the pure arrow
`H.ε.app (F₁.obj A.of) ≫ α.carrier.app A.of` at `A`. -/
def natTrans {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.functor M ⟶ OneCell.functor N :=
  (cokleisliTwoCell α).natTrans

/-- Co-Kleisli semantics sends the identity modification to the identity transformation. -/
@[simp]
theorem natTrans_id {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    natTrans (𝟙 M) = 𝟙 (OneCell.functor M) :=
  CokleisliBaseChange.TwoCell.natTrans_id (OneCell.cokleisliBaseChange M)

/-- Co-Kleisli semantics preserves composition of modifications in its given order. -/
@[simp]
theorem natTrans_comp {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} {M N P : X ⟶ Y}
    (α : M ⟶ N) (β : N ⟶ P) : natTrans (α ≫ β) = natTrans α ≫ natTrans β :=
  CokleisliBaseChange.TwoCell.natTrans_comp (cokleisliTwoCell α) (cokleisliTwoCell β)

/-- An ordinary compatible transformation gives a modification between the corresponding lax
transformations, with that carrier transformation as its component. -/
def ofCokleisliTwoCell {C D : Type u} [Category.{v} C] [Category.{v} D]
    {G : Comonad C} {H : Comonad D} {F Q : C ⥤ D}
    {M : CokleisliBaseChange G H F} {N : CokleisliBaseChange G H Q}
    (α : CokleisliBaseChange.TwoCell M N) :
    OneCell.ofCokleisliBaseChange M ⟶ OneCell.ofCokleisliBaseChange N where
  as :=
    { app _ := α.carrier.toCatHom₂
      naturality _ := by
        apply Cat.Hom₂.ext
        ext A
        exact α.compatibility_app A }

end TwoCell

namespace OneCell

/-- The identity lax transformation acts as the identity on co-Kleisli categories up to a
natural isomorphism with identity forward and inverse components. -/
def functorIdIso (X : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}) :
    functor (𝟙 X) ≅ 𝟭 (Cokleisli X.toComonadBicat.comonad) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    apply Cokleisli.hom_ext
    let G := X.toComonadBicat.comonad
    change (G.δ.app A.of ≫ G.map ((𝟙 (G.obj A.of) ≫ 𝟙 (G.obj A.of)) ≫ f.of)) ≫ G.ε.app B.of =
      (G.δ.app A.of ≫ G.map (G.ε.app A.of)) ≫ f.of
    simp)

/-- Composition of lax transformations acts as the composite co-Kleisli transports up to an
isomorphism with identity forward and inverse components. -/
def functorCompIso {X Y Z : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} (M : X ⟶ Y)
    (N : Y ⟶ Z) : functor (M ≫ N) ≅ functor M ⋙ functor N :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    apply Cokleisli.hom_ext
    let K := Z.toComonadBicat.comonad
    change (K.δ.app _ ≫ K.map ((𝟙 _ ≫
        (cokleisliBaseChange N).comparison.app ((carrier M).obj A.of) ≫ 𝟙 _ ≫
          (carrier N).map ((cokleisliBaseChange M).comparison.app A.of) ≫ 𝟙 _) ≫
            (carrier N).map ((carrier M).map f.of))) ≫ K.ε.app _ =
      (K.δ.app _ ≫ K.map (K.ε.app _)) ≫
        ((cokleisliBaseChange N).comparison.app ((carrier M).obj A.of) ≫
          (carrier N).map ((cokleisliBaseChange M).comparison.app A.of ≫ (carrier M).map f.of))
    simp)

end OneCell

/-- Co-Kleisli semantics sends a comonad in `Cat` to its co-Kleisli category, a lax
transformation to `f ↦ ψ_X ≫ F(f)`, and a modification to its pure components
`H.ε.app (F₁.obj A.of) ≫ α.carrier.app A.of`. The identity and composition isomorphisms have
identity components in both directions. -/
def cokleisliSemantics :
    Pseudofunctor (Bicategory.LaxTrans.ComonadBicat Cat.{v, u}) Cat.{v, u} where
  obj X := Cat.of (Cokleisli X.toComonadBicat.comonad)
  map M := (OneCell.functor M).toCatHom
  map₂ α := (TwoCell.natTrans α).toCatHom₂
  map₂_id M := congrArg NatTrans.toCatHom₂ (TwoCell.natTrans_id M)
  map₂_comp α β := congrArg NatTrans.toCatHom₂ (TwoCell.natTrans_comp α β)
  mapId X := Cat.Hom.isoMk (OneCell.functorIdIso X)
  mapComp M N := Cat.Hom.isoMk (OneCell.functorCompIso M N)
  map₂_whisker_left := by
    intro X Y Z M N P β
    apply Cat.Hom₂.ext
    ext A
    change (TwoCell.natTrans (Bicategory.whiskerLeft M β)).app A =
      𝟙 ((OneCell.functor N).obj ((OneCell.functor M).obj A)) ≫
        (TwoCell.natTrans β).app ((OneCell.functor M).obj A) ≫
          𝟙 ((OneCell.functor P).obj ((OneCell.functor M).obj A))
    rw [Category.id_comp, Category.comp_id]
    rfl
  map₂_whisker_right := by
    intro X Y Z M N α P
    apply Cat.Hom₂.ext
    ext A
    change (TwoCell.natTrans (Bicategory.whiskerRight α P)).app A =
      𝟙 ((OneCell.functor P).obj ((OneCell.functor M).obj A)) ≫
        (OneCell.functor P).map ((TwoCell.natTrans α).app A) ≫
          𝟙 ((OneCell.functor P).obj ((OneCell.functor N).obj A))
    rw [Category.id_comp, Category.comp_id]
    apply Cokleisli.hom_ext
    change Z.toComonadBicat.comonad.ε.app _ ≫
        (OneCell.carrier P).map ((TwoCell.carrier α).app A.of) =
      (OneCell.cokleisliBaseChange P).comparison.app _ ≫
        (OneCell.carrier P).map (Y.toComonadBicat.comonad.ε.app _ ≫
          (TwoCell.carrier α).app A.of)
    rw [Functor.map_comp, (OneCell.cokleisliBaseChange P).counit_app_assoc]
  map₂_associator := by
    intro W X Y Z L M N
    apply Cat.Hom₂.ext
    ext A
    let O := (OneCell.functor N).obj ((OneCell.functor M).obj ((OneCell.functor L).obj A))
    change (TwoCell.natTrans (Bicategory.associator L M N).hom).app A =
      𝟙 O ≫ (OneCell.functor N).map (𝟙 ((OneCell.functor M).obj ((OneCell.functor L).obj A))) ≫
        𝟙 O ≫ 𝟙 O ≫ 𝟙 O
    rw [Functor.map_id, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    apply Cokleisli.hom_ext
    exact Category.comp_id _
  map₂_left_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    change (TwoCell.natTrans (Bicategory.leftUnitor M).hom).app A =
      𝟙 ((OneCell.functor M).obj A) ≫ (OneCell.functor M).map (𝟙 A) ≫
        𝟙 ((OneCell.functor M).obj A)
    rw [Functor.map_id, Category.id_comp, Category.id_comp]
    apply Cokleisli.hom_ext
    exact Category.comp_id _
  map₂_right_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    change (TwoCell.natTrans (Bicategory.rightUnitor M).hom).app A =
      𝟙 ((OneCell.functor M).obj A) ≫ 𝟙 ((OneCell.functor M).obj A) ≫
        𝟙 ((OneCell.functor M).obj A)
    rw [Category.id_comp, Category.id_comp]
    apply Cokleisli.hom_ext
    exact Category.comp_id _

/-- Co-Kleisli semantics sends a bicategorical adjunction between comonads in `Cat` to an
adjunction of co-Kleisli transports. The unit is
`cokleisliSemantics.mapId.inv ≫ cokleisliSemantics.map₂ unit ≫ cokleisliSemantics.mapComp.hom`,
and the counit is
`cokleisliSemantics.mapComp.inv ≫ cokleisliSemantics.map₂ counit ≫ cokleisliSemantics.mapId.hom`,
evaluated in `Cat`. -/
def cokleisliAdjunction {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v, u}} {f : X ⟶ Y}
    {g : Y ⟶ X} (A : Bicategory.Adjunction f g) : OneCell.functor f ⊣ OneCell.functor g :=
  CategoryTheory.Adjunction.ofCat (cokleisliSemantics.mapAdjunction A)

end Comonad.CokleisliDoctrine

end CategoryTheory
