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

public import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Bicategory.Monad.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Coalgebra semantics of comonads in `Cat`

Mathlib's `Bicategory.OplaxTrans.ComonadBicat Cat` has oplax functors from the trivial
bicategory as objects, oplax transformations as 1-morphisms and modifications as
2-morphisms. Evaluation at the unique object gives ordinary comonads, comonad comparisons
`G ⋙ F ⟶ F ⋙ H`, and their compatible transformations.
Coalgebra semantics is a pseudofunctor to `Cat` whose identity and composition constraints
have identity carrier components. It carries bicategorical adjunctions to adjunctions of
coalgebra categories. Indexed families of comonads are pseudofunctors with invertible
evaluated comparisons.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category

universe w₀ v₀ u₀ v u

open Bicategory.OplaxTrans (ComonadBicat)

private theorem comonadBicat_context_hom_eq
    (f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩) :
    f = g := Discrete.ext (Subsingleton.elim _ _)

private theorem comonadBicat_map₂_app (X : ComonadBicat Cat.{v, u})
    {f g : (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨PUnit.unit⟩⟩}
    (η : f ⟶ g) (A : X.obj) :
    (X.map₂ η).toNatTrans.app A = eqToHom (by rw [comonadBicat_context_hom_eq f g]) := by
  obtain rfl : f = g := comonadBicat_context_hom_eq _ _
  rw [Subsingleton.elim η (𝟙 f), X.map₂_id]
  rfl

/-- The ordinary comonad of a comonad in `Cat` has endofunctor `X.hom`, counit
`X.mapId` and comultiplication `X.mapComp (𝟙 _) (𝟙 _)`, read as natural transformations. -/
def Bicategory.OplaxTrans.ComonadBicat.comonad (X : ComonadBicat Cat.{v, u}) :
    CategoryTheory.Comonad X.obj where
  toFunctor := X.hom.toFunctor
  ε := (X.mapId ⟨⟨PUnit.unit⟩⟩).toNatTrans
  δ := (X.mapComp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)).toNatTrans
  coassoc A := by
    have h := X.map₂_associator_app
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _) (𝟙 _) A
    simp only [comonadBicat_map₂_app, eqToHom_refl, Category.id_comp] at h
    exact h.symm
  left_counit A := by
    have h := X.map₂_rightUnitor_app
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) A
    rw [comonadBicat_map₂_app, eqToHom_refl] at h
    exact h.symm
  right_counit A := by
    have h := X.map₂_leftUnitor_app
      (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) A
    rw [comonadBicat_map₂_app, eqToHom_refl] at h
    exact h.symm

/-- The counit of the evaluated comonad is Mathlib's counit of the comonad structure on
`X.hom` (`ε[X.hom]`). -/
theorem Bicategory.OplaxTrans.ComonadBicat.comonad_ε (X : ComonadBicat Cat.{v, u}) :
    X.comonad.ε = (Bicategory.Comonad.counit (t := X.hom)).toNatTrans := rfl

/-- The comultiplication of the evaluated comonad is Mathlib's comultiplication of the
comonad structure on `X.hom` (`Δ[X.hom]`). -/
theorem Bicategory.OplaxTrans.ComonadBicat.comonad_δ (X : ComonadBicat Cat.{v, u}) :
    X.comonad.δ = (Bicategory.Comonad.comul (t := X.hom)).toNatTrans := by
  ext A
  change _ = (X.map₂ (Bicategory.rightUnitor _).inv).toNatTrans.app A ≫ _
  rw [comonadBicat_map₂_app, eqToHom_refl]
  exact (Category.id_comp _).symm

/-- An ordinary comonad `G` defines an oplax functor from the trivial bicategory to `Cat`,
with value `C`, arrow map `G`, unity map `ε`, composition map `δ` and identity 2-cell maps. -/
def Bicategory.OplaxTrans.ComonadBicat.ofComonad (C : Type u) [Category.{v} C]
    (G : CategoryTheory.Comonad C) : ComonadBicat Cat.{v, u} where
  obj _ := Cat.of C
  map _ := G.toFunctor.toCatHom
  map₂ _ := 𝟙 _
  map₂_id _ := rfl
  map₂_comp _ _ := by simp
  mapId _ := G.ε.toCatHom₂
  mapComp _ _ := G.δ.toCatHom₂
  mapComp_naturality_left := by intros; simp
  mapComp_naturality_right := by intros; simp
  map₂_associator := by
    intros
    apply Cat.Hom₂.ext
    ext A
    change 𝟙 _ ≫ G.δ.app A ≫ G.δ.app (G.obj A) = G.δ.app A ≫ G.map (G.δ.app A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, G.coassoc]
  map₂_leftUnitor := by
    intros
    apply Cat.Hom₂.ext
    ext A
    change 𝟙 _ = G.δ.app A ≫ G.map (G.ε.app A) ≫ 𝟙 _
    rw [Category.comp_id, G.right_counit]
  map₂_rightUnitor := by
    intros
    apply Cat.Hom₂.ext
    ext A
    change 𝟙 _ = G.δ.app A ≫ G.ε.app (G.obj A) ≫ 𝟙 _
    rw [Category.comp_id, G.left_counit]

/-- Evaluation of the oplax functor constructed from `G` recovers `G`. -/
@[simp]
theorem Bicategory.OplaxTrans.ComonadBicat.ofComonad_comonad (C : Type u) [Category.{v} C]
    (G : CategoryTheory.Comonad C) : (ComonadBicat.ofComonad C G).comonad = G := rfl

namespace Comonad.CoEMDoctrine

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

namespace OneCell

/-- The carrier functor of an oplax transformation between comonads in `Cat` is its
component at the unique object. -/
abbrev carrier {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) : X.obj ⥤ Y.obj :=
  (M.app ⟨⟨PUnit.unit⟩⟩).toFunctor

/-- Evaluation of an oplax transformation gives `λ : G ⋙ F ⟶ F ⋙ H`, satisfying
`λ_A ≫ ε^H_(F A) = F(ε^G_A)` and `λ_A ≫ δ^H_(F A) = F(δ^G_A) ≫ λ_(G A) ≫ H(λ_A)`. -/
def baseChange {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    CoEMBaseChange X.comonad Y.comonad (carrier M) where
  comparison :=
    (M.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))).toNatTrans
  counit_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (M.naturality_id ⟨⟨PUnit.unit⟩⟩))
    exact h A
  comultiplication_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (M.naturality_comp (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))) (𝟙 _)))
    exact h A

/-- An oplax transformation acts on coalgebras by `(A,a) ↦ (F A,F(a) ≫ λ_A)`, and on
morphisms by the image of their carrier morphisms under `F`. -/
def lift {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    X.comonad.Coalgebra ⥤ Y.comonad.Coalgebra :=
  (baseChange M).lift

/-- An ordinary comonad comparison gives an oplax transformation between the corresponding
comonads in `Cat`, with component `F` and naturality component `λ`. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {G : Comonad C} {H : Comonad D} {F : C ⥤ D} (M : CoEMBaseChange G H F) :
    ComonadBicat.ofComonad C G ⟶ ComonadBicat.ofComonad D H where
  app _ := F.toCatHom
  naturality _ := M.comparison.toCatHom₂
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    ext A
    exact (congrArg (fun q => q ≫ M.comparison.app A) (F.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  naturality_id _ := by
    apply Cat.Hom₂.ext
    ext A
    change M.comparison.app A ≫ H.ε.app (F.obj A) = F.map (G.ε.app A) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    exact M.counit_app A
  naturality_comp _ _ := by
    apply Cat.Hom₂.ext
    ext A
    change M.comparison.app A ≫ H.δ.app (F.obj A) =
      F.map (G.δ.app A) ≫ 𝟙 _ ≫ M.comparison.app (G.obj A) ≫ 𝟙 _ ≫
        H.map (M.comparison.app A) ≫ 𝟙 _
    simpa only [Category.id_comp, Category.comp_id] using M.comultiplication_app A

end OneCell

namespace TwoCell

/-- The carrier transformation of a modification is its component at the unique object. -/
abbrev carrier {X Y : ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.carrier M ⟶ OneCell.carrier N := (α.as.app ⟨⟨PUnit.unit⟩⟩).toNatTrans

/-- Evaluation of a modification gives the square
`M.λ_A ≫ H(α_A) = α_(G A) ≫ N.λ_A` for the evaluated comonad comparisons. -/
def baseChange {X Y : ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) :
    CoEMBaseChange.TwoCell (OneCell.baseChange M) (OneCell.baseChange N) where
  carrier := carrier α
  compatibility_app A := by
    have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans
      (α.as.naturality (𝟙 (⟨⟨PUnit.unit⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})))))
    exact (h A).symm

/-- A modification acts on coalgebras with carrier component `α.carrier.app A.A`. -/
def lift {X Y : ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) :
    OneCell.lift M ⟶ OneCell.lift N :=
  (baseChange α).lift

/-- Coalgebra semantics sends the identity modification to the identity transformation. -/
@[simp]
theorem lift_id {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) :
    lift (𝟙 M) = 𝟙 (OneCell.lift M) := by
  ext A
  rfl

/-- Coalgebra semantics preserves composition of modifications in its given order. -/
@[simp]
theorem lift_comp {X Y : ComonadBicat Cat.{v, u}} {M N P : X ⟶ Y}
    (α : M ⟶ N) (β : N ⟶ P) : lift (α ≫ β) = lift α ≫ lift β := by
  ext A
  rfl

/-- An ordinary compatible transformation gives a modification between the corresponding
oplax transformations, with that carrier transformation as its component. -/
def ofBaseChange {C D : Type u} [Category.{v} C] [Category.{v} D]
    {G : Comonad C} {H : Comonad D} {F Q : C ⥤ D}
    {M : CoEMBaseChange G H F} {N : CoEMBaseChange G H Q} (α : CoEMBaseChange.TwoCell M N) :
    OneCell.ofBaseChange M ⟶ OneCell.ofBaseChange N where
  as :=
    { app _ := α.carrier.toCatHom₂
      naturality _ := by
        apply Cat.Hom₂.ext
        ext A
        exact (α.compatibility_app A).symm }

end TwoCell

namespace OneCell

private theorem identity_comparison (X : ComonadBicat Cat.{v, u}) (A : X.obj) :
    (baseChange (𝟙 X)).comparison.app A = 𝟙 (X.comonad.obj A) := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

private theorem composite_comparison {X Y Z : ComonadBicat Cat.{v, u}}
    (M : X ⟶ Y) (N : Y ⟶ Z) (A : X.obj) :
    (baseChange (M ≫ N)).comparison.app A =
      (carrier N).map ((baseChange M).comparison.app A) ≫
        (baseChange N).comparison.app ((carrier M).obj A) := by
  change 𝟙 _ ≫ (carrier N).map ((baseChange M).comparison.app A) ≫ 𝟙 _ ≫
      (baseChange N).comparison.app ((carrier M).obj A) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The identity oplax transformation acts as the identity on coalgebras up to a natural
isomorphism with identity forward and inverse carrier components. -/
def liftIdIso (X : ComonadBicat Cat.{v, u}) :
    lift (𝟙 X) ≅ 𝟭 X.comonad.Coalgebra :=
  NatIso.ofComponents
    (fun A => Comonad.Coalgebra.isoMk (Iso.refl _) (by
      change (A.a ≫ (baseChange (𝟙 X)).comparison.app A.A) ≫
          X.comonad.map (𝟙 A.A) = 𝟙 A.A ≫ A.a
      rw [identity_comparison, Functor.map_id]
      exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (by
      intro A B f
      apply Comonad.Coalgebra.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      rw [Category.comp_id, Category.id_comp])

/-- Composition of oplax transformations acts as the composite coalgebra transports up to
an isomorphism with identity forward and inverse carrier components. -/
def liftCompIso {X Y Z : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) (N : Y ⟶ Z) :
    lift (M ≫ N) ≅ lift M ⋙ lift N :=
  NatIso.ofComponents
    (fun A => Comonad.Coalgebra.isoMk (Iso.refl _) (by
      change ((carrier N).map ((carrier M).map A.a) ≫
          (baseChange (M ≫ N)).comparison.app A.A) ≫ Z.comonad.map (𝟙 _) =
        𝟙 _ ≫ ((carrier N).map ((carrier M).map A.a ≫ (baseChange M).comparison.app A.A) ≫
          (baseChange N).comparison.app ((carrier M).obj A.A))
      rw [composite_comparison]
      simp only [Functor.map_id, Functor.map_comp, Category.id_comp, Category.assoc]
      exact Category.comp_id _))
    (by
      intro A B f
      apply Comonad.Coalgebra.Hom.ext
      change (carrier N).map ((carrier M).map f.f) ≫ 𝟙 _ =
        𝟙 _ ≫ (carrier N).map ((carrier M).map f.f)
      rw [Category.comp_id, Category.id_comp])

/-- An oplax transformation with invertible evaluated comparison gives a strong comonad
comparison with the same counit and comultiplication equations. -/
def strongBaseChange {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y)
    [IsIso (baseChange M).comparison] :
    StrongCoEMBaseChange X.comonad Y.comonad (carrier M) where
  toCoEMBaseChange := baseChange M
  comparison_isIso := inferInstance

/-- An invertible evaluated comparison identifies transported cofree coalgebras with cofree
coalgebras. The hom carrier is the comparison component, and the inverse carrier is its
categorical inverse. -/
def cofreeIso {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y)
    [IsIso (baseChange M).comparison] :
    X.comonad.cofree ⋙ lift M ≅ carrier M ⋙ Y.comonad.cofree :=
  (strongBaseChange M).cofreeIso

end OneCell

/-- Coalgebra semantics sends a comonad in `Cat` to its coalgebra category, an oplax
transformation to `(A,a) ↦ (F A,F(a) ≫ λ_A)`, and a modification to its carrier
components. The identity and composition isomorphisms have identity carrier maps in both
directions. -/
def semantics : Pseudofunctor (ComonadBicat Cat.{v, u}) Cat.{v, max v u} where
  obj X := Cat.of X.comonad.Coalgebra
  map M := (OneCell.lift M).toCatHom
  map₂ α := (TwoCell.lift α).toCatHom₂
  map₂_id M := congrArg NatTrans.toCatHom₂ (TwoCell.lift_id M)
  map₂_comp α β := congrArg NatTrans.toCatHom₂ (TwoCell.lift_comp α β)
  mapId X := Cat.Hom.isoMk (OneCell.liftIdIso X)
  mapComp M N := Cat.Hom.isoMk (OneCell.liftCompIso M N)
  map₂_whisker_left := by
    intro X Y Z M N P α
    apply Cat.Hom₂.ext
    ext A
    apply Comonad.Coalgebra.Hom.ext
    change (TwoCell.carrier α).app ((OneCell.carrier M).obj A.A) =
      𝟙 _ ≫ (TwoCell.carrier α).app ((OneCell.carrier M).obj A.A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right := by
    intro X Y Z M N α P
    apply Cat.Hom₂.ext
    ext A
    apply Comonad.Coalgebra.Hom.ext
    change (OneCell.carrier P).map ((TwoCell.carrier α).app A.A) =
      𝟙 _ ≫ (OneCell.carrier P).map ((TwoCell.carrier α).app A.A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  map₂_associator := by
    intro W X Y Z L M N
    apply Cat.Hom₂.ext
    ext A
    apply Comonad.Coalgebra.Hom.ext
    change 𝟙 _ = 𝟙 _ ≫ (OneCell.carrier N).map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact ((OneCell.carrier N).map_id _).symm
  map₂_left_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    apply Comonad.Coalgebra.Hom.ext
    change 𝟙 ((OneCell.carrier M).obj A.A) = 𝟙 ((OneCell.carrier M).obj A.A) ≫
      (OneCell.carrier M).map (𝟙 A.A) ≫ 𝟙 ((OneCell.carrier M).obj A.A)
    simp
  map₂_right_unitor := by
    intro X Y M
    apply Cat.Hom₂.ext
    ext A
    apply Comonad.Coalgebra.Hom.ext
    change 𝟙 ((OneCell.carrier M).obj A.A) = 𝟙 ((OneCell.carrier M).obj A.A) ≫
      𝟙 ((OneCell.carrier M).obj A.A) ≫ 𝟙 ((OneCell.carrier M).obj A.A)
    simp

/-- Coalgebra semantics sends a bicategorical adjunction between comonads in `Cat` to an
adjunction of coalgebra transports. The unit is
`semantics.mapId.inv ≫ semantics.map₂ unit ≫ semantics.mapComp.hom`, and the counit is
`semantics.mapComp.inv ≫ semantics.map₂ counit ≫ semantics.mapId.hom`, evaluated in `Cat`. -/
def liftAdjunction {X Y : ComonadBicat Cat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) : OneCell.lift f ⊣ OneCell.lift g :=
  CategoryTheory.Adjunction.ofCat (semantics.mapAdjunction A)

/-- An indexed family of comonads in `Cat` is a pseudofunctor from a bicategory `B` such
that every evaluated comparison `G ⋙ F ⟶ F ⋙ H` is invertible. -/
structure IndexedComonadFamily (B : Type u₀) [Bicategory.{w₀, v₀} B] where
  /-- The pseudofunctor of comonads in `Cat`, oplax transformations and modifications. -/
  toPseudofunctor : Pseudofunctor B (ComonadBicat Cat.{v, u})
  /-- Invertibility of each evaluated substitution comparison. -/
  comparison_isIso : ∀ {X Y : B} (f : X ⟶ Y),
    IsIso (OneCell.baseChange (toPseudofunctor.map f)).comparison

namespace IndexedComonadFamily

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- Each evaluated comparison along `f` in an indexed family is invertible. -/
instance (D : IndexedComonadFamily.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    IsIso (OneCell.baseChange (D.toPseudofunctor.map f)).comparison :=
  D.comparison_isIso f

/-- Substitution along `f` identifies transported cofree coalgebras with cofree coalgebras.
Its hom carrier at `A` is the evaluated comparison component, and its inverse carrier is the
component's inverse. -/
def cofreeBaseChangeIso (D : IndexedComonadFamily.{w₀, v₀, u₀, v, u} B) {X Y : B} (f : X ⟶ Y) :
    (ComonadBicat.comonad (D.toPseudofunctor.obj X)).cofree ⋙
        OneCell.lift (D.toPseudofunctor.map f) ≅
      OneCell.carrier (D.toPseudofunctor.map f) ⋙
        (ComonadBicat.comonad (D.toPseudofunctor.obj Y)).cofree :=
  OneCell.cofreeIso (D.toPseudofunctor.map f)

end IndexedComonadFamily

/-- Any pseudofunctor of comonads in `Cat` gives a pseudofunctor of coalgebra categories by
composition with `semantics`; invertibility of its evaluated comparisons is not required. -/
def coalgebraSemantics {B : Type u₀} [Bicategory.{w₀, v₀} B]
    (D : Pseudofunctor B (ComonadBicat Cat.{v, u})) :
    Pseudofunctor B Cat.{v, max v u} :=
  D.comp semantics

end Comonad.CoEMDoctrine

end CategoryTheory
