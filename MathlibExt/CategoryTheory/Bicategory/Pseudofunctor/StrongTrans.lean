/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Product
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Base API for strong transformations

This file provides the base strong-transformation API for whiskering
reassociation, coherence iso forms, conjugation, and generic modification
support.

Primitive whole-field extensionality `st_ext` and `st_hext` live in
`StrongTransExt`, which is their correct narrow home; this file imports
`StrongTransExt` so downstream names remain available via transitive import.
`ext'` and `ext` are corollaries of `st_ext`.

## Main definitions

* `Pseudofunctor.pfWhiskerLeft_comp_pf`,
  `Pseudofunctor.pfWhiskerRight_comp_pf`,
  `Pseudofunctor.pfWhiskerRight_pfWhiskerLeft` – reassociation identifications
  as heterogeneous equalities, proved via `st_hext`.
* `Pseudofunctor.StrongTrans.naturalityIdIso`,
  `Pseudofunctor.StrongTrans.naturalityCompIso` – iso-level forms of
  `naturality_id` and `naturality_comp`.
* `Pseudofunctor.StrongTrans.conjNatIso` – conjugation natural isomorphism.
* `Pseudofunctor.StrongTrans.Modification.naturality_inv` – inverse form of
  modification naturality.

Product bicategory component `simp` lemmas (`Bicategory.Prod.*`) live in
`Pseudofunctor.Prod`; this file publicly imports that module so existing
consumers retaining `Pseudofunctor.StrongTrans` import continue to have those
lemmas available.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Pseudofunctor

section Reassociation

universe wR1 wR2 wR3 wR4 vR1 vR2 vR3 vR4 uR1 uR2 uR3 uR4
variable {A : Type uR1} [Bicategory.{wR1, vR1} A]
variable {B : Type uR2} [Bicategory.{wR2, vR2} B]
variable {C : Type uR3} [Bicategory.{wR3, vR3} C]
variable {D : Type uR4} [Bicategory.{wR4, vR4} D]

open StrongTrans

variable {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} {H H' : C ⥤ᵖ D}

/-- Whiskering on the left by a composite pseudofunctor is heterogeneously
equal to whiskering twice. The two sides have identical components and
naturality data; they differ only in type by `Pseudofunctor.comp_assoc`. -/
lemma pfWhiskerLeft_comp_pf (w : H ⟶ H') :
    HEq (pfWhiskerLeft (F.comp G) w) (pfWhiskerLeft F (pfWhiskerLeft G w)) :=
  st_hext (comp_assoc F G H) (comp_assoc F G H') HEq.rfl HEq.rfl

/-- Whiskering on the right by a composite pseudofunctor is heterogeneously
equal to whiskering twice. This is the only reassociation lemma with
nontrivial content: one `map₂_comp` rearrangement in the naturality proof. -/
lemma pfWhiskerRight_comp_pf (u : F ⟶ F') :
    HEq (pfWhiskerRight (pfWhiskerRight u G) H) (pfWhiskerRight u (G.comp H)) := by
  apply st_hext (comp_assoc F G H) (comp_assoc F' G H)
  · dsimp [pfWhiskerRight, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp, Prefunctor.comp]
    exact HEq.rfl
  · apply heq_of_eq
    funext a b f
    ext
    dsimp [pfWhiskerRight, rwNat, Pseudofunctor.comp]
    have key :
        (H.mapComp (G.map (F.map f)) (G.map (u.app b))).inv ≫
          H.map₂ ((G.mapComp (F.map f) (u.app b)).inv ≫ G.map₂ (u.naturality f).hom ≫
            (G.mapComp (u.app a) (F'.map f)).hom) ≫
          (H.mapComp (G.map (u.app a)) (G.map (F'.map f))).hom =
        ((H.mapComp (G.map (F.map f)) (G.map (u.app b))).inv ≫
            H.map₂ (G.mapComp (F.map f) (u.app b)).inv) ≫
          H.map₂ (G.map₂ (u.naturality f).hom) ≫
            H.map₂ (G.mapComp (u.app a) (F'.map f)).hom ≫
            (H.mapComp (G.map (u.app a)) (G.map (F'.map f))).hom := by
      rw [H.map₂_comp, H.map₂_comp]
      simp only [Category.assoc]
    exact key

/-- Mixed reassociation: right whiskering then left whiskering is
heterogeneously equal to left then right. -/
lemma pfWhiskerRight_pfWhiskerLeft (v : G ⟶ G') :
    HEq (pfWhiskerRight (pfWhiskerLeft F v) H)
      (pfWhiskerLeft F (pfWhiskerRight v H)) :=
  st_hext (comp_assoc F G H) (comp_assoc F G' H) HEq.rfl HEq.rfl

end Reassociation

section ConjNatIso

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Conjugation natural isomorphism for a strong transformation.

For `η : F ⟶ G`, this provides the iso between post-whiskering by `η`
and pre-whiskering by `η` at the level of hom-functors. Its canonical home
is this module; `Biequivalence` re-exports via import for compatibility. -/
def StrongTrans.conjNatIso {F G : B ⥤ᵖ C} (η : F ⟶ G) (a b : B) :
    F.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.postcomp (F.obj a) (η.app b) ≅
      G.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.precomp (G.obj b) (η.app a) :=
  NatIso.ofComponents (fun f => η.naturality f) (fun θ => η.naturality_naturality θ)

@[simp] lemma StrongTrans.conjNatIso_hom_app {F G : B ⥤ᵖ C} (η : F ⟶ G) (a b : B)
    (f : a ⟶ b) : (StrongTrans.conjNatIso η a b).hom.app f = (η.naturality f).hom := rfl

end ConjNatIso

section IsoForms

open Bicategory Category

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
variable {F G : A ⥤ᵖ D}

theorem StrongTrans.naturalityIdIso (η : F ⟶ G) (a : A) :
    η.naturality (𝟙 a) ≪≫ whiskerLeftIso (η.app a) (G.mapId a) =
      whiskerRightIso (F.mapId a) (η.app a) ≪≫ λ_ (η.app a) ≪≫ (ρ_ (η.app a)).symm :=
  Iso.ext (η.naturality_id a)

theorem StrongTrans.naturalityCompIso (η : F ⟶ G) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    η.naturality (f ≫ g) ≪≫ whiskerLeftIso (η.app a) (G.mapComp f g) =
      whiskerRightIso (F.mapComp f g) (η.app c) ≪≫
        α_ (F.map f) (F.map g) (η.app c) ≪≫
        whiskerLeftIso (F.map f) (η.naturality g) ≪≫
        (α_ (F.map f) (η.app b) (G.map g)).symm ≪≫
        whiskerRightIso (η.naturality f) (G.map g) ≪≫
        α_ (η.app a) (G.map f) (G.map g) :=
  Iso.ext (η.naturality_comp f g)

end IsoForms

namespace StrongTrans

section InverseNaturalityForms

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable {F G : B ⥤ᵖ C}

/-- Form of `naturality_id_inv` that `StrongTrans.op` `naturality_id` needs.

In `Bᵒᵖ` the goal carries `(η.app a).op.unop` bookkeeping; stating the content
in `B` and closing the `op` field with `exact` avoids a motive mismatch. -/
lemma naturality_id_inv_whiskerRight (α : F ⟶ G) (a : B) :
    (α.naturality (𝟙 a)).inv ≫ (F.mapId a).hom ▷ α.app a =
      α.app a ◁ (G.mapId a).hom ≫ (ρ_ (α.app a)).hom ≫ (λ_ (α.app a)).inv := by
  rw [naturality_id_inv]
  simp

/-- Form of `naturality_comp_inv` that `StrongTrans.op` `naturality_comp` needs.

For `f g : Bᵒᵖ`, `f.unop : b.unop ⟶ a.unop` and `g.unop : c.unop ⟶ b.unop`,
so the fields arrive as `u := g.unop`, `v := f.unop`, mirroring the swap in
`F.op.mapComp f g = Iso.op2_unop (F.mapComp g.unop f.unop)`. -/
lemma naturality_comp_inv_whiskerRight (α : F ⟶ G) {x y z : B} (u : x ⟶ y) (v : y ⟶ z) :
    (α.naturality (u ≫ v)).inv ≫ (F.mapComp u v).hom ▷ α.app z =
      α.app x ◁ (G.mapComp u v).hom ≫ (α_ _ _ _).inv ≫
        (α.naturality u).inv ▷ G.map v ≫ (α_ _ _ _).hom ≫
          F.map u ◁ (α.naturality v).inv ≫ (α_ _ _ _).inv := by
  rw [naturality_comp_inv]
  simp

end InverseNaturalityForms

end StrongTrans

section ModificationSupport

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
variable {F G : B ⥤ᵖ C}

lemma StrongTrans.Modification.naturality_inv {η θ : F ⟶ G} (Γ : Modification η θ) {a b : B}
    (f : a ⟶ b) :
    Γ.app a ▷ G.map f ≫ (θ.naturality f).inv =
      (η.naturality f).inv ≫ F.map f ◁ Γ.app b := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (Γ.naturality f).symm

end ModificationSupport

end Pseudofunctor

end CategoryTheory
