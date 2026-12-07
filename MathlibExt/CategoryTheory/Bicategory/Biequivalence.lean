/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Functor
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.EssentialImage
public import MathlibExt.CategoryTheory.Functor.EssSurj
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Biequivalences of bicategories

Bicategorical equivalence following Gurski Def 4.4.1, 4.4.4. Mathlib has
`Bicategory.Equivalence` for adjoint equivalence between objects in a fixed
bicategory, but no biequivalence between bicategories, no `symm`/`trans`
for object equivalences, and no whiskering API.

Narrow non-adjoint equivalence with chosen unit/counit lives in
`Equivalence.Specified` as `SpecifiedEquivalence`, re-exported via public
imports.

Minimal production API:
* `Bicategory.IsEquivalent` – propositional existence with `refl`, `symm`,
  `trans`, `ofSpecified`
* `Bicategory.Equivalence.symm`, `trans`, `toSpecified` – compatibility via
  public imports, making `≌` an equivalence relation
* `Pseudofunctor.mapSpecifiedEquivalence`, `mapEquivalence` – preserve
  equivalences
* `Pseudofunctor.isEquivalent_of_map` – a locally biequivalent pseudofunctor
  reflects `IsEquivalent`, with no biessential-surjectivity hypothesis
* `Pseudofunctor.IsBiequivalence` – biessentially surjective and locally an
  equivalence, with `id`, `comp`, decomposition into four obligations
* Whiskering by an equivalence 1-cell is equivalence of hom-categories
* Invariance of `IsBiequivalence` under equivalence of pseudofunctors
* `Pseudofunctor.QuasiInverse` and `(B)` direction

No global instances; proofs constructive except where `Classical.choice`
required by `Functor.IsEquivalence`. Generic `bendR`, `bendL`, `mate` in
`Specified` module.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Two objects are equivalent when there exists an adjoint equivalence between them. -/
def IsEquivalent (a b : B) : Prop := Nonempty (a ≌ b)

namespace IsEquivalent

variable {a b c : B}

theorem refl (a : B) : IsEquivalent a a := ⟨Equivalence.id a⟩

theorem symm (h : IsEquivalent a b) : IsEquivalent b a :=
  ⟨h.some.symm⟩

theorem trans (h : IsEquivalent a b) (k : IsEquivalent b c) : IsEquivalent a c :=
  ⟨((SpecifiedEquivalence.ofEquivalence h.some).trans
      (SpecifiedEquivalence.ofEquivalence k.some)).adjointify⟩

theorem ofSpecified (e : SpecifiedEquivalence a b) : IsEquivalent a b :=
  ⟨e.adjointify⟩

end IsEquivalent

namespace Equivalence

variable {a b c : B}

/-- Transitivity for bicategorical equivalences via specified composition and adjointification. -/
def trans (e : a ≌ b) (f : b ≌ c) : a ≌ c :=
  (SpecifiedEquivalence.ofEquivalence e |>.trans (SpecifiedEquivalence.ofEquivalence f)).adjointify

@[simp] lemma trans_hom (e : a ≌ b) (f : b ≌ c) : (e.trans f).hom = e.hom ≫ f.hom := rfl
@[simp] lemma trans_inv (e : a ≌ b) (f : b ≌ c) : (e.trans f).inv = f.inv ≫ e.inv := rfl
@[simp] lemma trans_unit (e : a ≌ b) (f : b ≌ c) :
    (e.trans f).unit = (SpecifiedEquivalence.ofEquivalence e |>.trans _).unit := rfl

theorem equivalence_isEquivalent : _root_.Equivalence (IsEquivalent (B := B)) where
  refl := IsEquivalent.refl
  symm := IsEquivalent.symm
  trans := IsEquivalent.trans

end Equivalence

end Bicategory

namespace Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- Image of a specified equivalence under a pseudofunctor. -/
@[simps hom inv]
def mapSpecifiedEquivalence (F : A ⥤ᵖ B) {a b : A}
    (e : Bicategory.SpecifiedEquivalence a b) :
    Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b) where
  hom := F.map e.hom
  inv := F.map e.inv
  unit := (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv
  counit := (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b

/-- Image of an adjoint equivalence under a pseudofunctor. -/
def mapEquivalence (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) : F.obj a ≌ F.obj b :=
  (F.mapSpecifiedEquivalence (Bicategory.SpecifiedEquivalence.ofEquivalence e)).adjointify

@[simp] lemma mapEquivalence_hom (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalence e).hom = F.map e.hom := rfl
@[simp] lemma mapEquivalence_inv (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalence e).inv = F.map e.inv := rfl

theorem isEquivalent_map (F : A ⥤ᵖ B) {a b : A} (h : Bicategory.IsEquivalent a b) :
    Bicategory.IsEquivalent (F.obj a) (F.obj b) := ⟨F.mapEquivalence h.some⟩

end Pseudofunctor

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Biessential surjectivity: every target object is equivalent to an object in the image. -/
def IsBiessentiallySurjective (F : B ⥤ᵖ C) : Prop :=
  ∀ c : C, ∃ b : B, Bicategory.IsEquivalent (F.obj b) c

/-- Local equivalence: each hom functor is an equivalence of categories. -/
def IsLocalEquivalence (F : B ⥤ᵖ C) : Prop :=
  ∀ a b : B, (F.toPrelaxFunctor.mapFunctor a b).IsEquivalence

/-- A biequivalence of bicategories: biessentially surjective and locally an equivalence.
Gurski Definition 4.4.4, formulation (A). -/
structure IsBiequivalence (F : B ⥤ᵖ C) : Prop where
  biessSurj : F.IsBiessentiallySurjective
  localEquivalence : F.IsLocalEquivalence

namespace IsBiequivalence

theorem mapFunctor_isEquivalence {F : B ⥤ᵖ C} (h : F.IsBiequivalence) (a b : B) :
    (F.toPrelaxFunctor.mapFunctor a b).IsEquivalence := h.localEquivalence a b

end IsBiequivalence

@[simp] lemma id_mapFunctor (a b : B) :
    (Pseudofunctor.id B).toPrelaxFunctor.mapFunctor a b = 𝟭 (a ⟶ b) := by
  dsimp [Pseudofunctor.id, PrelaxFunctor.id, Prefunctor.id, PrelaxFunctor.mapFunctor,
    PrelaxFunctorStruct.id]
  fapply Functor.ext
  · intro X; rfl
  · intro X Y f; simp

theorem isBiequivalence_id : (Pseudofunctor.id B).IsBiequivalence where
  biessSurj b := ⟨b, Bicategory.IsEquivalent.refl b⟩
  localEquivalence a b := by
    rw [id_mapFunctor]
    exact inferInstanceAs ((𝟭 (a ⟶ b)).IsEquivalence)

lemma comp_mapFunctor (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a b : B) :
    (F.comp G).toPrelaxFunctor.mapFunctor a b =
      F.toPrelaxFunctor.mapFunctor a b ⋙ G.toPrelaxFunctor.mapFunctor (F.obj a) (F.obj b) := rfl

theorem IsBiequivalence.comp {F : B ⥤ᵖ C} {G : C ⥤ᵖ D}
    (hF : F.IsBiequivalence) (hG : G.IsBiequivalence) : (F.comp G).IsBiequivalence where
  biessSurj z := by
    obtain ⟨c, hc⟩ := hG.biessSurj z
    obtain ⟨b, hb⟩ := hF.biessSurj c
    exact ⟨b, Bicategory.IsEquivalent.trans (G.isEquivalent_map hb) hc⟩
  localEquivalence a b := by
    have h1 := hF.localEquivalence a b
    have h2 := hG.localEquivalence (F.obj a) (F.obj b)
    exact @Functor.isEquivalence_trans _ _ _ _ _ _
      (F.toPrelaxFunctor.mapFunctor a b) (G.toPrelaxFunctor.mapFunctor (F.obj a) (F.obj b)) h1 h2

/-- Local fullness obligation. -/
def IsLocallyFull (F : B ⥤ᵖ C) : Prop :=
  ∀ a b : B, (F.toPrelaxFunctor.mapFunctor a b).Full

/-- Local faithfulness obligation. -/
def IsLocallyFaithful (F : B ⥤ᵖ C) : Prop :=
  ∀ a b : B, (F.toPrelaxFunctor.mapFunctor a b).Faithful

/-- Local essential surjectivity obligation. -/
def IsLocallyEssSurj (F : B ⥤ᵖ C) : Prop :=
  ∀ a b : B, (F.toPrelaxFunctor.mapFunctor a b).EssSurj

/-- Local biequivalence bundles the three local obligations. -/
structure IsLocalBiequivalence (F : B ⥤ᵖ C) : Prop where
  locallyFull : F.IsLocallyFull
  locallyFaithful : F.IsLocallyFaithful
  locallyEssSurj : F.IsLocallyEssSurj

namespace IsLocalBiequivalence

variable {F : B ⥤ᵖ C}

theorem mapFunctor_isEquivalence (h : F.IsLocalBiequivalence) (a b : B) :
    (F.toPrelaxFunctor.mapFunctor a b).IsEquivalence where
  faithful := h.locallyFaithful a b
  full := h.locallyFull a b
  essSurj := h.locallyEssSurj a b

end IsLocalBiequivalence


/-- Lift the actual specified image equivalence using local object preimages
and fully faithful preimages of its two composite isomorphisms. -/
noncomputable def reflectSpecifiedEquivalence (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b)) :
    Bicategory.SpecifiedEquivalence a b := by
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Fba := F.toPrelaxFunctor.mapFunctor b a
  let Faa := F.toPrelaxFunctor.mapFunctor a a
  let Fbb := F.toPrelaxFunctor.mapFunctor b b
  let _ : Fab.IsEquivalence := hF.mapFunctor_isEquivalence a b
  let _ : Fba.IsEquivalence := hF.mapFunctor_isEquivalence b a
  let _ : Faa.IsEquivalence := hF.mapFunctor_isEquivalence a a
  let _ : Fbb.IsEquivalence := hF.mapFunctor_isEquivalence b b
  let f : a ⟶ b := Fab.objPreimage e.hom
  let g : b ⟶ a := Fba.objPreimage e.inv
  let ef : F.map f ≅ e.hom := Fab.objObjPreimageIso e.hom
  let eg : F.map g ≅ e.inv := Fba.objObjPreimageIso e.inv
  let pair : F.map f ≫ F.map g ≅ e.hom ≫ e.inv :=
    Bicategory.whiskerRightIso ef (F.map g) ≪≫
      Bicategory.whiskerLeftIso e.hom eg
  let pair' : F.map g ≫ F.map f ≅ e.inv ≫ e.hom :=
    Bicategory.whiskerRightIso eg (F.map f) ≪≫
      Bicategory.whiskerLeftIso e.inv ef
  let unitImage : F.map (𝟙 a) ≅ F.map (f ≫ g) :=
    F.mapId a ≪≫ e.unit ≪≫ pair.symm ≪≫ (F.mapComp f g).symm
  let counitImage : F.map (g ≫ f) ≅ F.map (𝟙 b) :=
    F.mapComp g f ≪≫ pair' ≪≫ e.counit ≪≫ (F.mapId b).symm
  let ffaa := Functor.FullyFaithful.ofFullyFaithful Faa
  let ffbb := Functor.FullyFaithful.ofFullyFaithful Fbb
  exact
    { hom := f
      inv := g
      unit := ffaa.preimageIso unitImage
      counit := ffbb.preimageIso counitImage }

/-- The chosen comparison from the image of the lifted hom to the original
specified hom, not just a statement that the objects are equivalent. -/
noncomputable def reflectSpecifiedEquivalenceHomIso (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b)) :
    F.map (F.reflectSpecifiedEquivalence hF e).hom ≅ e.hom := by
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let _ : Fab.IsEquivalence := hF.mapFunctor_isEquivalence a b
  change Fab.obj (Fab.objPreimage e.hom) ≅ e.hom
  exact Fab.objObjPreimageIso e.hom

/-- The chosen comparison from the image of the lifted inverse to the original
specified inverse. -/
noncomputable def reflectSpecifiedEquivalenceInvIso (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b)) :
    F.map (F.reflectSpecifiedEquivalence hF e).inv ≅ e.inv := by
  let Fba := F.toPrelaxFunctor.mapFunctor b a
  let _ : Fba.IsEquivalence := hF.mapFunctor_isEquivalence b a
  change Fba.obj (Fba.objPreimage e.inv) ≅ e.inv
  exact Fba.objObjPreimageIso e.inv

/-- Mapping the whole raw unit recovers the specified unit-image paste. -/
theorem reflectSpecifiedEquivalence_map_unit (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b)) :
    let f := (F.reflectSpecifiedEquivalence hF e).hom
    let g := (F.reflectSpecifiedEquivalence hF e).inv
    let pair :=
      Bicategory.whiskerRightIso (F.reflectSpecifiedEquivalenceHomIso hF e) (F.map g) ≪≫
        Bicategory.whiskerLeftIso e.hom (F.reflectSpecifiedEquivalenceInvIso hF e)
    (F.toPrelaxFunctor.mapFunctor a a).mapIso (F.reflectSpecifiedEquivalence hF e).unit =
      F.mapId a ≪≫ e.unit ≪≫ pair.symm ≪≫ (F.mapComp f g).symm := by
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Fba := F.toPrelaxFunctor.mapFunctor b a
  let Faa := F.toPrelaxFunctor.mapFunctor a a
  let _ : Fab.IsEquivalence := hF.mapFunctor_isEquivalence a b
  let _ : Fba.IsEquivalence := hF.mapFunctor_isEquivalence b a
  let _ : Faa.IsEquivalence := hF.mapFunctor_isEquivalence a a
  let f : a ⟶ b := Fab.objPreimage e.hom
  let g : b ⟶ a := Fba.objPreimage e.inv
  let ef : F.map f ≅ e.hom := Fab.objObjPreimageIso e.hom
  let eg : F.map g ≅ e.inv := Fba.objObjPreimageIso e.inv
  let pair : F.map f ≫ F.map g ≅ e.hom ≫ e.inv :=
    Bicategory.whiskerRightIso ef (F.map g) ≪≫ Bicategory.whiskerLeftIso e.hom eg
  let image : F.map (𝟙 a) ≅ F.map (f ≫ g) :=
    F.mapId a ≪≫ e.unit ≪≫ pair.symm ≪≫ (F.mapComp f g).symm
  let ffaa := Functor.FullyFaithful.ofFullyFaithful Faa
  change Faa.mapIso (ffaa.preimageIso image) = image
  exact ffaa.isoEquiv.apply_symm_apply image

/-- Mapping the whole raw counit recovers its specified counit-image paste.
No statement about the adjusted counit of an adjointification is made. -/
theorem reflectSpecifiedEquivalence_map_counit (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.SpecifiedEquivalence (F.obj a) (F.obj b)) :
    let f := (F.reflectSpecifiedEquivalence hF e).hom
    let g := (F.reflectSpecifiedEquivalence hF e).inv
    let pair' :=
      Bicategory.whiskerRightIso (F.reflectSpecifiedEquivalenceInvIso hF e) (F.map f) ≪≫
        Bicategory.whiskerLeftIso e.inv (F.reflectSpecifiedEquivalenceHomIso hF e)
    (F.toPrelaxFunctor.mapFunctor b b).mapIso (F.reflectSpecifiedEquivalence hF e).counit =
      F.mapComp g f ≪≫ pair' ≪≫ e.counit ≪≫ (F.mapId b).symm := by
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Fba := F.toPrelaxFunctor.mapFunctor b a
  let Fbb := F.toPrelaxFunctor.mapFunctor b b
  let _ : Fab.IsEquivalence := hF.mapFunctor_isEquivalence a b
  let _ : Fba.IsEquivalence := hF.mapFunctor_isEquivalence b a
  let _ : Fbb.IsEquivalence := hF.mapFunctor_isEquivalence b b
  let f : a ⟶ b := Fab.objPreimage e.hom
  let g : b ⟶ a := Fba.objPreimage e.inv
  let ef : F.map f ≅ e.hom := Fab.objObjPreimageIso e.hom
  let eg : F.map g ≅ e.inv := Fba.objObjPreimageIso e.inv
  let pair' : F.map g ≫ F.map f ≅ e.inv ≫ e.hom :=
    Bicategory.whiskerRightIso eg (F.map f) ≪≫ Bicategory.whiskerLeftIso e.inv ef
  let image : F.map (g ≫ f) ≅ F.map (𝟙 b) :=
    F.mapComp g f ≪≫ pair' ≪≫ e.counit ≪≫ (F.mapId b).symm
  let ffbb := Functor.FullyFaithful.ofFullyFaithful Fbb
  change Fbb.mapIso (ffbb.preimageIso image) = image
  exact ffbb.isoEquiv.apply_symm_apply image

/-- A locally biequivalent pseudofunctor reflects equivalence of objects in its
image: local biequivalence suffices, and no global biessential surjectivity is
required. The conclusion is mere existence of a lifted equivalence, not
compatibility with the chosen target equivalence.

The proof delegates to `reflectSpecifiedEquivalence`. Its adjointification
retains the reflected hom, inverse, and raw unit while adjusting the counit. -/
theorem isEquivalent_of_map (F : B ⥤ᵖ C)
    (hF : F.IsLocalBiequivalence) {a b : B}
    (e : Bicategory.IsEquivalent (F.obj a) (F.obj b)) :
    Bicategory.IsEquivalent a b :=
  Bicategory.IsEquivalent.ofSpecified
    (F.reflectSpecifiedEquivalence hF e.some.toSpecified)

theorem isLocalBiequivalence_iff (F : B ⥤ᵖ C) :
    F.IsLocalBiequivalence ↔ F.IsLocalEquivalence :=
  ⟨fun h a b => h.mapFunctor_isEquivalence a b,
   fun h => ⟨fun a b => (h a b).full, fun a b => (h a b).faithful, fun a b => (h a b).essSurj⟩⟩

theorem isBiequivalence_iff (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔ F.IsLocalBiequivalence ∧ F.IsBiessentiallySurjective :=
  ⟨fun h => ⟨(isLocalBiequivalence_iff F).2 h.localEquivalence, h.biessSurj⟩,
   fun h => ⟨h.2, (isLocalBiequivalence_iff F).1 h.1⟩⟩

theorem IsBiequivalence.isLocalBiequivalence {F : B ⥤ᵖ C} (h : F.IsBiequivalence) :
    F.IsLocalBiequivalence := ((isBiequivalence_iff F).1 h).1

theorem IsLocalBiequivalence.isBiequivalence {F : B ⥤ᵖ C}
    (h : F.IsLocalBiequivalence) (hs : F.IsBiessentiallySurjective) : F.IsBiequivalence :=
  (isBiequivalence_iff F).2 ⟨h, hs⟩

theorem isLocalBiequivalence_id : (Pseudofunctor.id B).IsLocalBiequivalence :=
  isBiequivalence_id.isLocalBiequivalence

theorem IsLocalBiequivalence.comp {F : B ⥤ᵖ C} {G : C ⥤ᵖ D}
    (hF : F.IsLocalBiequivalence) (hG : G.IsLocalBiequivalence) :
    (F.comp G).IsLocalBiequivalence :=
  (isLocalBiequivalence_iff _).2 fun a b => by
    have h1 := hF.mapFunctor_isEquivalence a b
    have h2 := hG.mapFunctor_isEquivalence (F.obj a) (F.obj b)
    exact @Functor.isEquivalence_trans _ _ _ _ _ _
      (F.toPrelaxFunctor.mapFunctor a b) (G.toPrelaxFunctor.mapFunctor (F.obj a) (F.obj b)) h1 h2

end Pseudofunctor

namespace Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

theorem isLocalEquivalence_iff_of_equivalence {F G : B ⥤ᵖ C}
    (e : Bicategory.Equivalence F G) : F.IsLocalEquivalence ↔ G.IsLocalEquivalence := by
  constructor
  · intro hF a b
    let F_ab := F.toPrelaxFunctor.mapFunctor a b
    let G_ab := G.toPrelaxFunctor.mapFunctor a b
    let post := Bicategory.postcomp (F.obj a) (e.hom.app b)
    let pre := Bicategory.precomp (G.obj b) (e.hom.app a)
    have hpost : post.IsEquivalence :=
      Bicategory.isEquivalence_postcomp (F.obj a) (Bicategory.Equivalence.appEquiv e b)
    have hpre : pre.IsEquivalence :=
      Bicategory.isEquivalence_precomp (Bicategory.Equivalence.appEquiv e a) (G.obj b)
    have hF_ab : F_ab.IsEquivalence := hF a b
    have hFG : (F_ab ⋙ post).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ F_ab post hF_ab hpost
    have hconj : (F_ab ⋙ post ≅ G_ab ⋙ pre) := StrongTrans.conjNatIso e.hom a b
    have hGpre : (G_ab ⋙ pre).IsEquivalence :=
      (Functor.isEquivalence_iff_of_iso hconj).mp hFG
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ G_ab pre hpre hGpre
  · intro hG a b
    let F_ab := F.toPrelaxFunctor.mapFunctor a b
    let G_ab := G.toPrelaxFunctor.mapFunctor a b
    let post := Bicategory.postcomp (F.obj a) (e.hom.app b)
    let pre := Bicategory.precomp (G.obj b) (e.hom.app a)
    have hpost : post.IsEquivalence :=
      Bicategory.isEquivalence_postcomp (F.obj a) (Bicategory.Equivalence.appEquiv e b)
    have hpre : pre.IsEquivalence :=
      Bicategory.isEquivalence_precomp (Bicategory.Equivalence.appEquiv e a) (G.obj b)
    have hG_ab : G_ab.IsEquivalence := hG a b
    have hGpre : (G_ab ⋙ pre).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ G_ab pre hG_ab hpre
    have hconj := StrongTrans.conjNatIso e.hom a b
    have hFpost : (F_ab ⋙ post).IsEquivalence :=
      (Functor.isEquivalence_iff_of_iso hconj.symm).mp hGpre
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ F_ab post hpost hFpost

theorem isBiessentiallySurjective_iff_of_equivalence {F G : B ⥤ᵖ C}
    (e : Bicategory.Equivalence F G) :
    F.IsBiessentiallySurjective ↔ G.IsBiessentiallySurjective := by
  constructor
  · intro h c
    obtain ⟨b, hb⟩ := h c
    exact ⟨b, Bicategory.IsEquivalent.trans ⟨(Bicategory.Equivalence.appEquiv e b).symm⟩ hb⟩
  · intro h c
    obtain ⟨b, hb⟩ := h c
    exact ⟨b, Bicategory.IsEquivalent.trans ⟨Bicategory.Equivalence.appEquiv e b⟩ hb⟩

theorem isBiequivalence_iff_of_equivalence {F G : B ⥤ᵖ C}
    (e : Bicategory.Equivalence F G) : F.IsBiequivalence ↔ G.IsBiequivalence := by
  constructor
  · exact fun h => ⟨(isBiessentiallySurjective_iff_of_equivalence e).1 h.biessSurj,
      (isLocalEquivalence_iff_of_equivalence e).1 h.localEquivalence⟩
  · exact fun h => ⟨(isBiessentiallySurjective_iff_of_equivalence e).2 h.biessSurj,
      (isLocalEquivalence_iff_of_equivalence e).2 h.localEquivalence⟩

end Pseudofunctor

namespace Pseudofunctor

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Quasi-inverse formulation (B) of biequivalence: pseudofunctor with inverse up to equivalence. -/
structure QuasiInverse (F : B ⥤ᵖ C) where
  /-- The inverse pseudofunctor `C ⥤ᵖ B`. -/
  inverse : C ⥤ᵖ B
  /-- Equivalence `F.comp inverse ≌ id B`. -/
  unitEquiv : Bicategory.Equivalence (F.comp inverse) (Pseudofunctor.id B)
  /-- Equivalence `inverse.comp F ≌ id C`. -/
  counitEquiv : Bicategory.Equivalence (inverse.comp F) (Pseudofunctor.id C)

/-- Existence of a quasi-inverse (propositional). -/
def HasQuasiInverse (F : B ⥤ᵖ C) : Prop := Nonempty F.QuasiInverse

namespace QuasiInverse

variable {F : B ⥤ᵖ C}

/-- A quasi-inverse yields a biequivalence: formulation (B) implies (A). -/
theorem isBiequivalence (Q : F.QuasiInverse) : F.IsBiequivalence where
  biessSurj := by
    intro c
    refine ⟨Q.inverse.obj c, ?_⟩
    have e := Bicategory.Equivalence.appEquiv Q.counitEquiv c
    exact ⟨e⟩
  localEquivalence := by
    intro a b
    let Fa := F.obj a
    let Fb := F.obj b
    let G := Q.inverse.toPrelaxFunctor.mapFunctor Fa Fb
    let a' := Q.inverse.obj Fa
    let b' := Q.inverse.obj Fb
    let F_ab := F.toPrelaxFunctor.mapFunctor a b
    let F' := F.toPrelaxFunctor.mapFunctor a' b'
    have hFG : (F_ab ⋙ G).IsEquivalence := by
      have heq := isLocalEquivalence_iff_of_equivalence Q.unitEquiv
      have h := heq.2 isBiequivalence_id.localEquivalence a b
      dsimp [Fa, Fb, a', b', G, F_ab, F', comp_mapFunctor] at h ⊢
      exact h
    have hGF' : (G ⋙ F').IsEquivalence := by
      have heq := isLocalEquivalence_iff_of_equivalence Q.counitEquiv
      have h := heq.2 isBiequivalence_id.localEquivalence Fa Fb
      dsimp [Fa, Fb, a', b', G, F_ab, F', comp_mapFunctor] at h ⊢
      exact h
    let FG := F_ab ⋙ G
    let GF := G ⋙ F'
    let FG_equiv := @Functor.asEquivalence _ _ _ _ FG hFG
    let GF_equiv := @Functor.asEquivalence _ _ _ _ GF hGF'
    let FG_inv := FG_equiv.inverse
    let GF_inv := GF_equiv.inverse
    let L := FG_inv ⋙ F_ab
    let R := F' ⋙ GF_inv
    have hL_unit : L ⋙ G ≅ 𝟭 _ := by
      calc
        L ⋙ G = (FG_inv ⋙ F_ab) ⋙ G := rfl
        _ ≅ FG_inv ⋙ (F_ab ⋙ G) := Functor.associator _ _ _
        _ = FG_inv ⋙ FG := rfl
        _ ≅ 𝟭 _ := FG_equiv.counitIso
    have hR_unit : 𝟭 _ ≅ G ⋙ R := by
      calc
        𝟭 _ ≅ GF ⋙ GF_inv := GF_equiv.unitIso
        _ = (G ⋙ F') ⋙ GF_inv := rfl
        _ ≅ G ⋙ (F' ⋙ GF_inv) := Functor.associator _ _ _
        _ = G ⋙ R := rfl
    have hLR : L ≅ R := by
      calc
        L ≅ L ⋙ 𝟭 _ := (Functor.rightUnitor L).symm
        _ ≅ L ⋙ G ⋙ R := Functor.isoWhiskerLeft L hR_unit
        _ ≅ 𝟭 _ ⋙ R := Functor.isoWhiskerRight hL_unit R
        _ ≅ R := Functor.leftUnitor R
    have hR_counit : R ⋙ G ≅ 𝟭 _ := by
      calc
        R ⋙ G ≅ L ⋙ G := Functor.isoWhiskerRight hLR.symm G
        _ ≅ 𝟭 _ := hL_unit
    have hG : G.IsEquivalence := Functor.IsEquivalence.mk' R hR_unit hR_counit
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ F_ab G hG hFG

end QuasiInverse

theorem HasQuasiInverse.isBiequivalence {F : B ⥤ᵖ C} (h : F.HasQuasiInverse) :
    F.IsBiequivalence := h.some.isBiequivalence

end Pseudofunctor

end CategoryTheory
