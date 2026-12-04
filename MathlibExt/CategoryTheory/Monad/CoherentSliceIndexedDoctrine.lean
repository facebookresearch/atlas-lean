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

public import MathlibExt.CategoryTheory.Monad.EilenbergMooreDoctrine
public import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreDoctrine
public import MathlibExt.CategoryTheory.Comma.Over.PullbackPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Indexed families of monads and comonads on an indexed category

Evaluation at the unique object of the trivial bicategory is a pseudofunctor from monads in a
bicategory `B` to `B`, and likewise for comonads; its identity and composition isomorphisms are
identities. For a pseudofunctor `P : B ⥤ᵖ Cat`, an indexed family of monads on `P` is an
indexed family of monads `D` together with a strong transformation from the carriers of `D`
to `P` whose components are equivalences of categories. Its naturality isomorphisms identify
each carrier substitution functor with `P.map f`, compatibly with the identity and composition
isomorphisms of `D` and of `P`. With `P = Over.pullbackPseudofunctor C` this gives indexed
families of monads on the slices of a category with pullbacks, whose substitution is pullback.
The identity monads and identity comonads on the categories `P.obj b` form such families.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory

universe w₀ v₀ u₀ v u

open Bicategory.LaxTrans (MonadBicat)
open Bicategory.OplaxTrans (ComonadBicat)

section Forget

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans

/-- Evaluation at the unique object sends a monad in `B` to its object, a lax transformation to
its component and a modification to its component. Its identity and composition isomorphisms
are identities. -/
def Bicategory.LaxTrans.MonadBicat.forget (B : Type u₀) [Bicategory.{w₀, v₀} B] :
    Pseudofunctor (MonadBicat B) B where
  obj X := X.obj ⟨⟨PUnit.unit⟩⟩
  map M := M.app ⟨⟨PUnit.unit⟩⟩
  map₂ α := α.as.app ⟨⟨PUnit.unit⟩⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f g h η := by
    change f.app _ ◁ η.as.app _ =
      𝟙 (f.app _ ≫ g.app _) ≫ f.app _ ◁ η.as.app _ ≫ 𝟙 (f.app _ ≫ h.app _)
    simp
  map₂_whisker_right η h := by
    change η.as.app _ ▷ h.app _ =
      𝟙 (_ ≫ h.app _) ≫ η.as.app _ ▷ h.app _ ≫ 𝟙 (_ ≫ h.app _)
    simp
  map₂_associator f g h := by
    change (α_ (f.app _) (g.app _) (h.app _)).hom =
      𝟙 ((f.app _ ≫ g.app _) ≫ h.app _) ≫ 𝟙 (f.app _ ≫ g.app _) ▷ h.app _ ≫
        (α_ (f.app _) (g.app _) (h.app _)).hom ≫ f.app _ ◁ 𝟙 (g.app _ ≫ h.app _) ≫
          𝟙 (f.app _ ≫ g.app _ ≫ h.app _)
    simp
  map₂_left_unitor f := by
    change (λ_ (f.app _)).hom =
      𝟙 (𝟙 _ ≫ f.app _) ≫ 𝟙 (𝟙 _) ▷ f.app _ ≫ (λ_ (f.app _)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (f.app _)).hom =
      𝟙 (f.app _ ≫ 𝟙 _) ≫ f.app _ ◁ 𝟙 (𝟙 _) ≫ (ρ_ (f.app _)).hom
    simp

end Forget

section ForgetComonad

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

/-- Evaluation at the unique object sends a comonad in `B` to its object, an oplax
transformation to its component and a modification to its component. Its identity and
composition isomorphisms are identities. -/
def Bicategory.OplaxTrans.ComonadBicat.forget (B : Type u₀) [Bicategory.{w₀, v₀} B] :
    Pseudofunctor (ComonadBicat B) B where
  obj X := X.obj
  map M := M.app ⟨⟨PUnit.unit⟩⟩
  map₂ α := α.as.app ⟨⟨PUnit.unit⟩⟩
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f g h η := by
    change f.app _ ◁ η.as.app _ =
      𝟙 (f.app _ ≫ g.app _) ≫ f.app _ ◁ η.as.app _ ≫ 𝟙 (f.app _ ≫ h.app _)
    simp
  map₂_whisker_right η h := by
    change η.as.app _ ▷ h.app _ =
      𝟙 (_ ≫ h.app _) ≫ η.as.app _ ▷ h.app _ ≫ 𝟙 (_ ≫ h.app _)
    simp
  map₂_associator f g h := by
    change (α_ (f.app _) (g.app _) (h.app _)).hom =
      𝟙 ((f.app _ ≫ g.app _) ≫ h.app _) ≫ 𝟙 (f.app _ ≫ g.app _) ▷ h.app _ ≫
        (α_ (f.app _) (g.app _) (h.app _)).hom ≫ f.app _ ◁ 𝟙 (g.app _ ≫ h.app _) ≫
          𝟙 (f.app _ ≫ g.app _ ≫ h.app _)
    simp
  map₂_left_unitor f := by
    change (λ_ (f.app _)).hom =
      𝟙 (𝟙 _ ≫ f.app _) ≫ 𝟙 (𝟙 _) ▷ f.app _ ≫ (λ_ (f.app _)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (f.app _)).hom =
      𝟙 (f.app _ ≫ 𝟙 _) ≫ f.app _ ◁ 𝟙 (𝟙 _) ≫ (ρ_ (f.app _)).hom
    simp

end ForgetComonad

section Identity

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- The identity monad on `a`: the lax functor from the trivial bicategory with value `a`, arrow
map `𝟙 a`, identity 2-cell maps, unity map `𝟙 (𝟙 a)` and composition map `(λ_ (𝟙 a)).hom`. -/
abbrev Bicategory.LaxTrans.MonadBicat.ofObj (a : B) : MonadBicat B where
  obj _ := a
  map _ := 𝟙 a
  map₂ _ := 𝟙 (𝟙 a)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  mapId _ := 𝟙 (𝟙 a)
  mapComp _ _ := (λ_ (𝟙 a)).hom
  map₂_associator := by intros; simp
  map₂_leftUnitor := by intros; simp
  map₂_rightUnitor := by intros; simp

/-- The lax transformation between identity monads given by `f : a ⟶ b`, with component `f`
and naturality component `(ρ_ f).hom ≫ (λ_ f).inv : f ≫ 𝟙 b ⟶ 𝟙 a ≫ f`. -/
abbrev Bicategory.LaxTrans.MonadBicat.ofHom {a b : B} (f : a ⟶ b) :
    MonadBicat.ofObj a ⟶ MonadBicat.ofObj b where
  app _ := f
  naturality _ := (ρ_ f).hom ≫ (λ_ f).inv
  naturality_naturality := by intros; simp
  naturality_id := by intros; simp
  naturality_comp := by intros; simp

/-- The modification between identity-monad transformations given by `θ : f ⟶ g`, with
component `θ`. -/
def Bicategory.LaxTrans.MonadBicat.ofHom₂ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    MonadBicat.ofHom f ⟶ MonadBicat.ofHom g where
  as :=
    { app _ := θ
      naturality := by intros; simp }

private theorem monadBicat_id_naturality (X : MonadBicat B)
    {a b : LocallyDiscrete (Discrete PUnit.{1})} (f : a ⟶ b) :
    (𝟙 X : X ⟶ X).naturality f = (λ_ (X.map f)).hom ≫ (ρ_ (X.map f)).inv := rfl

private theorem monadBicat_comp_naturality {X Y Z : MonadBicat B} (M : X ⟶ Y) (N : Y ⟶ Z)
    {a b : LocallyDiscrete (Discrete PUnit.{1})} (f : a ⟶ b) :
    (M ≫ N).naturality f = (α_ _ _ _).hom ≫ M.app a ◁ N.naturality f ≫ (α_ _ _ _).inv ≫
      M.naturality f ▷ N.app b ≫ (α_ _ _ _).hom := rfl

variable (B) in
/-- Identity monads form a pseudofunctor `B ⥤ᵖ MonadBicat B`, sending `a` to `ofObj a`, `f` to
`ofHom f` and `θ` to `ofHom₂ θ`. Its identity and composition isomorphisms have identity
components. -/
def Bicategory.LaxTrans.MonadBicat.identity : Pseudofunctor B (MonadBicat B) where
  obj := MonadBicat.ofObj
  map := MonadBicat.ofHom
  map₂ := MonadBicat.ofHom₂
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := Lax.LaxTrans.isoMk (fun _ => Iso.refl (𝟙 a)) (by
    intros
    rw [monadBicat_id_naturality]
    simp only [Iso.refl_hom]
    bicategory)
  mapComp f g := Lax.LaxTrans.isoMk (fun _ => Iso.refl (f ≫ g)) (by
    intros
    rw [monadBicat_comp_naturality]
    simp only [Iso.refl_hom]
    bicategory)
  map₂_whisker_left := by
    intro a b c f g h η
    apply Lax.LaxTrans.homCategory.ext
    intro
    change f ◁ η = 𝟙 (f ≫ g) ≫ f ◁ η ≫ 𝟙 (f ≫ h)
    simp
  map₂_whisker_right := by
    intro a b c f g η h
    apply Lax.LaxTrans.homCategory.ext
    intro
    change η ▷ h = 𝟙 (f ≫ h) ≫ η ▷ h ≫ 𝟙 (g ≫ h)
    simp
  map₂_associator := by
    intro a b c d f g h
    apply Lax.LaxTrans.homCategory.ext
    intro
    change (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫
      f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)
    simp
  map₂_left_unitor := by
    intro a b f
    apply Lax.LaxTrans.homCategory.ext
    intro
    change (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom
    simp
  map₂_right_unitor := by
    intro a b f
    apply Lax.LaxTrans.homCategory.ext
    intro
    change (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom
    simp

end Identity

section IdentityComonad

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- The identity comonad on `a`: the oplax functor from the trivial bicategory with value `a`,
arrow map `𝟙 a`, identity 2-cell maps, unity map `𝟙 (𝟙 a)` and composition map
`(λ_ (𝟙 a)).inv`. -/
abbrev Bicategory.OplaxTrans.ComonadBicat.ofObj (a : B) : ComonadBicat B where
  obj _ := a
  map _ := 𝟙 a
  map₂ _ := 𝟙 (𝟙 a)
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  mapId _ := 𝟙 (𝟙 a)
  mapComp _ _ := (λ_ (𝟙 a)).inv
  map₂_associator := by intros; simp
  map₂_leftUnitor := by intros; simp
  map₂_rightUnitor := by intros; simp

/-- The identity comonad on `a` is Mathlib's comonad `mkOfComonad (𝟙 a)` for the comonoid
structure of the monoidal unit `𝟙 a`. -/
theorem Bicategory.OplaxTrans.ComonadBicat.ofObj_eq_mkOfComonad (a : B) :
    ComonadBicat.ofObj a = ComonadBicat.mkOfComonad (𝟙 a) := rfl

/-- The oplax transformation between identity comonads given by `f : a ⟶ b`, with component
`f` and naturality component `(λ_ f).hom ≫ (ρ_ f).inv : 𝟙 a ≫ f ⟶ f ≫ 𝟙 b`. -/
abbrev Bicategory.OplaxTrans.ComonadBicat.ofHom {a b : B} (f : a ⟶ b) :
    ComonadBicat.ofObj a ⟶ ComonadBicat.ofObj b where
  app _ := f
  naturality _ := (λ_ f).hom ≫ (ρ_ f).inv
  naturality_naturality := by intros; simp
  naturality_id := by intros; simp
  naturality_comp := by intros; simp

/-- The modification between identity-comonad transformations given by `θ : f ⟶ g`, with
component `θ`. -/
def Bicategory.OplaxTrans.ComonadBicat.ofHom₂ {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    ComonadBicat.ofHom f ⟶ ComonadBicat.ofHom g where
  as :=
    { app _ := θ
      naturality := by intros; simp }

private theorem comonadBicat_id_naturality (X : ComonadBicat B)
    {a b : LocallyDiscrete (Discrete PUnit.{1})} (f : a ⟶ b) :
    (𝟙 X : X ⟶ X).naturality f = (ρ_ (X.map f)).hom ≫ (λ_ (X.map f)).inv := rfl

private theorem comonadBicat_comp_naturality {X Y Z : ComonadBicat B} (M : X ⟶ Y) (N : Y ⟶ Z)
    {a b : LocallyDiscrete (Discrete PUnit.{1})} (f : a ⟶ b) :
    (M ≫ N).naturality f = (α_ _ _ _).inv ≫ M.naturality f ▷ N.app b ≫ (α_ _ _ _).hom ≫
      M.app a ◁ N.naturality f ≫ (α_ _ _ _).inv := rfl

variable (B) in
/-- Identity comonads form a pseudofunctor `B ⥤ᵖ ComonadBicat B`, sending `a` to `ofObj a`, `f`
to `ofHom f` and `θ` to `ofHom₂ θ`. Its identity and composition isomorphisms have identity
components. -/
def Bicategory.OplaxTrans.ComonadBicat.identity : Pseudofunctor B (ComonadBicat B) where
  obj := ComonadBicat.ofObj
  map := ComonadBicat.ofHom
  map₂ := ComonadBicat.ofHom₂
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := Oplax.OplaxTrans.isoMk (fun _ => Iso.refl (𝟙 a)) (by
    intros
    rw [comonadBicat_id_naturality]
    simp only [Iso.refl_hom]
    bicategory)
  mapComp f g := Oplax.OplaxTrans.isoMk (fun _ => Iso.refl (f ≫ g)) (by
    intros
    rw [comonadBicat_comp_naturality]
    simp only [Iso.refl_hom]
    bicategory)
  map₂_whisker_left := by
    intro a b c f g h η
    apply Oplax.OplaxTrans.homCategory.ext
    intro
    change f ◁ η = 𝟙 (f ≫ g) ≫ f ◁ η ≫ 𝟙 (f ≫ h)
    simp
  map₂_whisker_right := by
    intro a b c f g η h
    apply Oplax.OplaxTrans.homCategory.ext
    intro
    change η ▷ h = 𝟙 (f ≫ h) ≫ η ▷ h ≫ 𝟙 (g ≫ h)
    simp
  map₂_associator := by
    intro a b c d f g h
    apply Oplax.OplaxTrans.homCategory.ext
    intro
    change (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫
      f ◁ 𝟙 (g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)
    simp
  map₂_left_unitor := by
    intro a b f
    apply Oplax.OplaxTrans.homCategory.ext
    intro
    change (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom
    simp
  map₂_right_unitor := by
    intro a b f
    apply Oplax.OplaxTrans.homCategory.ext
    intro
    change (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom
    simp

end IdentityComonad

namespace Monad.EMDoctrine

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- An indexed family of monads on `P : B ⥤ᵖ Cat` is an indexed family of monads in `Cat`
together with a strong transformation from its carriers, the composite with
`MonadBicat.forget Cat`, to `P`, whose components are equivalences of categories. -/
structure IndexedMonadFamilyOn (P : Pseudofunctor B Cat.{v, u}) extends
    IndexedMonadFamily.{w₀, v₀, u₀, v, u} B where
  /-- The identification of the carriers with the categories and functors of `P`. -/
  toIndexedCategory :
    Pseudofunctor.StrongTrans (toPseudofunctor.comp (MonadBicat.forget Cat.{v, u})) P
  /-- Each component of the identification is an equivalence of categories. -/
  isEquivalence (b : B) : (toIndexedCategory.app b).toFunctor.IsEquivalence

namespace IndexedMonadFamilyOn

variable {P : Pseudofunctor B Cat.{v, u}}

/-- Substitution along `f` on carriers followed by the identification at the target is
isomorphic to the identification at the source followed by `P.map f`; this is the naturality
isomorphism of the identification, read as a natural isomorphism. -/
def reindexIso (D : IndexedMonadFamilyOn P) {b b' : B} (f : b ⟶ b') :
    OneCell.carrier (D.toPseudofunctor.map f) ⋙ (D.toIndexedCategory.app b').toFunctor ≅
      (D.toIndexedCategory.app b).toFunctor ⋙ (P.map f).toFunctor :=
  Cat.Hom.toNatIso (D.toIndexedCategory.naturality f)

/-- Compatibility with the identity constraints: at `A`,
`reindexIso (𝟙 b)` followed by `P.mapId b` is the image of the carrier component of the
family's identity constraint. -/
theorem reindexIso_id_hom_app (D : IndexedMonadFamilyOn P) (b : B)
    (A : MonadBicat.carrier (D.toPseudofunctor.obj b)) :
    (D.reindexIso (𝟙 b)).hom.app A ≫
        (P.mapId b).hom.toNatTrans.app ((D.toIndexedCategory.app b).toFunctor.obj A) =
      (D.toIndexedCategory.app b).toFunctor.map
        ((TwoCell.carrier (D.toPseudofunctor.mapId b).hom).app A) := by
  have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (D.toIndexedCategory.naturality_id b))
  exact (h A).trans (congrArg (D.toIndexedCategory.app b).toFunctor.map (Category.comp_id _))

/-- Compatibility with the composition constraints: at `A`, `reindexIso (f ≫ g)` followed by
`P.mapComp f g` is the image of the carrier component of the family's composition constraint,
followed by `reindexIso g` at the substituted object and the image under `P.map g` of
`reindexIso f`. -/
theorem reindexIso_comp_hom_app (D : IndexedMonadFamilyOn P) {b b' b'' : B} (f : b ⟶ b')
    (g : b' ⟶ b'') (A : MonadBicat.carrier (D.toPseudofunctor.obj b)) :
    (D.reindexIso (f ≫ g)).hom.app A ≫
        (P.mapComp f g).hom.toNatTrans.app ((D.toIndexedCategory.app b).toFunctor.obj A) =
      (D.toIndexedCategory.app b'').toFunctor.map
          ((TwoCell.carrier (D.toPseudofunctor.mapComp f g).hom).app A) ≫
        (D.reindexIso g).hom.app ((OneCell.carrier (D.toPseudofunctor.map f)).obj A) ≫
          (P.map g).toFunctor.map ((D.reindexIso f).hom.app A) := by
  have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (D.toIndexedCategory.naturality_comp f g))
  refine (h A).trans ?_
  congr 1
  exact congrArg (D.toIndexedCategory.app b'').toFunctor.map (Category.comp_id _)

variable (P) in
/-- The identity monads on the categories `P.obj b` form an indexed family of monads on `P`.
Its pseudofunctor is `P` followed by `MonadBicat.identity Cat`, its carrier identification has
identity components and unitor naturality isomorphisms, and its comparisons are the unitor
isomorphisms `P.map f ⋙ 𝟭 ≅ 𝟭 ⋙ P.map f`. -/
def identity : IndexedMonadFamilyOn P where
  toPseudofunctor := P.comp (MonadBicat.identity Cat.{v, u})
  comparison_isIso f := by
    change IsIso
      (Bicategory.rightUnitor (P.map f) ≪≫ (Bicategory.leftUnitor (P.map f)).symm).hom.toNatTrans
    infer_instance
  toIndexedCategory :=
    { app b := 𝟙 (P.obj b)
      naturality f := Bicategory.rightUnitor (P.map f) ≪≫ (Bicategory.leftUnitor (P.map f)).symm
      naturality_naturality θ := by
        change P.map₂ θ ▷ 𝟙 _ ≫ ((ρ_ _).hom ≫ (λ_ _).inv) = ((ρ_ _).hom ≫ (λ_ _).inv) ≫
          𝟙 _ ◁ P.map₂ θ
        bicategory
      naturality_id b := by
        change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (P.mapId b).hom =
          (((P.mapId b).hom ≫ 𝟙 _) ≫ 𝟙 _) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
        bicategory
      naturality_comp f g := by
        change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (P.mapComp f g).hom =
          (((P.mapComp f g).hom ≫ 𝟙 _) ≫ 𝟙 _) ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
            P.map f ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
              ((ρ_ _).hom ≫ (λ_ _).inv) ▷ P.map g ≫ (α_ _ _ _).hom
        bicategory }
  isEquivalence b := by
    change (𝟭 (P.obj b)).IsEquivalence
    infer_instance

end IndexedMonadFamilyOn

end Monad.EMDoctrine

namespace Comonad.CoEMDoctrine

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- An indexed family of comonads on `P : B ⥤ᵖ Cat` is an indexed family of comonads in `Cat`
together with a strong transformation from its carriers, the composite with
`ComonadBicat.forget Cat`, to `P`, whose components are equivalences of categories. -/
structure IndexedComonadFamilyOn (P : Pseudofunctor B Cat.{v, u}) extends
    IndexedComonadFamily.{w₀, v₀, u₀, v, u} B where
  /-- The identification of the carriers with the categories and functors of `P`. -/
  toIndexedCategory :
    Pseudofunctor.StrongTrans (toPseudofunctor.comp (ComonadBicat.forget Cat.{v, u})) P
  /-- Each component of the identification is an equivalence of categories. -/
  isEquivalence (b : B) : (toIndexedCategory.app b).toFunctor.IsEquivalence

namespace IndexedComonadFamilyOn

variable {P : Pseudofunctor B Cat.{v, u}}

/-- Substitution along `f` on carriers followed by the identification at the target is
isomorphic to the identification at the source followed by `P.map f`; this is the naturality
isomorphism of the identification, read as a natural isomorphism. -/
def reindexIso (D : IndexedComonadFamilyOn P) {b b' : B} (f : b ⟶ b') :
    OneCell.carrier (D.toPseudofunctor.map f) ⋙ (D.toIndexedCategory.app b').toFunctor ≅
      (D.toIndexedCategory.app b).toFunctor ⋙ (P.map f).toFunctor :=
  Cat.Hom.toNatIso (D.toIndexedCategory.naturality f)

/-- Compatibility with the identity constraints: at `A`,
`reindexIso (𝟙 b)` followed by `P.mapId b` is the image of the carrier component of the
family's identity constraint. -/
theorem reindexIso_id_hom_app (D : IndexedComonadFamilyOn P) (b : B)
    (A : (D.toPseudofunctor.obj b).obj) :
    (D.reindexIso (𝟙 b)).hom.app A ≫
        (P.mapId b).hom.toNatTrans.app ((D.toIndexedCategory.app b).toFunctor.obj A) =
      (D.toIndexedCategory.app b).toFunctor.map
        ((TwoCell.carrier (D.toPseudofunctor.mapId b).hom).app A) := by
  have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (D.toIndexedCategory.naturality_id b))
  exact (h A).trans (congrArg (D.toIndexedCategory.app b).toFunctor.map (Category.comp_id _))

/-- Compatibility with the composition constraints: at `A`, `reindexIso (f ≫ g)` followed by
`P.mapComp f g` is the image of the carrier component of the family's composition constraint,
followed by `reindexIso g` at the substituted object and the image under `P.map g` of
`reindexIso f`. -/
theorem reindexIso_comp_hom_app (D : IndexedComonadFamilyOn P) {b b' b'' : B} (f : b ⟶ b')
    (g : b' ⟶ b'') (A : (D.toPseudofunctor.obj b).obj) :
    (D.reindexIso (f ≫ g)).hom.app A ≫
        (P.mapComp f g).hom.toNatTrans.app ((D.toIndexedCategory.app b).toFunctor.obj A) =
      (D.toIndexedCategory.app b'').toFunctor.map
          ((TwoCell.carrier (D.toPseudofunctor.mapComp f g).hom).app A) ≫
        (D.reindexIso g).hom.app ((OneCell.carrier (D.toPseudofunctor.map f)).obj A) ≫
          (P.map g).toFunctor.map ((D.reindexIso f).hom.app A) := by
  have h := to_app_of% (congrArg Cat.Hom₂.toNatTrans (D.toIndexedCategory.naturality_comp f g))
  refine (h A).trans ?_
  congr 1
  exact congrArg (D.toIndexedCategory.app b'').toFunctor.map (Category.comp_id _)

variable (P) in
/-- The identity comonads on the categories `P.obj b` form an indexed family of comonads on `P`.
Its pseudofunctor is `P` followed by `ComonadBicat.identity Cat`, its carrier identification has
identity components and unitor naturality isomorphisms, and its comparisons are the unitor
isomorphisms `𝟭 ⋙ P.map f ≅ P.map f ⋙ 𝟭`. -/
def identity : IndexedComonadFamilyOn P where
  toPseudofunctor := P.comp (ComonadBicat.identity Cat.{v, u})
  comparison_isIso f := by
    change IsIso
      (Bicategory.leftUnitor (P.map f) ≪≫ (Bicategory.rightUnitor (P.map f)).symm).hom.toNatTrans
    infer_instance
  toIndexedCategory :=
    { app b := 𝟙 (P.obj b)
      naturality f := Bicategory.rightUnitor (P.map f) ≪≫ (Bicategory.leftUnitor (P.map f)).symm
      naturality_naturality θ := by
        change P.map₂ θ ▷ 𝟙 _ ≫ ((ρ_ _).hom ≫ (λ_ _).inv) = ((ρ_ _).hom ≫ (λ_ _).inv) ≫
          𝟙 _ ◁ P.map₂ θ
        bicategory
      naturality_id b := by
        change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (P.mapId b).hom =
          (((P.mapId b).hom ≫ 𝟙 _) ≫ 𝟙 _) ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
        bicategory
      naturality_comp f g := by
        change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (P.mapComp f g).hom =
          (((P.mapComp f g).hom ≫ 𝟙 _) ≫ 𝟙 _) ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
            P.map f ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
              ((ρ_ _).hom ≫ (λ_ _).inv) ▷ P.map g ≫ (α_ _ _ _).hom
        bicategory }
  isEquivalence b := by
    change (𝟭 (P.obj b)).IsEquivalence
    infer_instance

end IndexedComonadFamilyOn

end Comonad.CoEMDoctrine

end CategoryTheory
