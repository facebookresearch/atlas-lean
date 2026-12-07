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

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom
public import MathlibExt.CategoryTheory.StrictThreeCategory.Basic

/-!
# Clean strict-to-weak hom layers (X4 Hom)

For a strict 3-category `C`, this layer provides the first complete weak
wrapping step used by the later `TricategoryStruct` layer:

* `AsTricategory C := C.Obj` with `Quiver` hom `C.One`,
* for fixed `a b` and `f g : C.One a b`, a `Category (C.Two f g)` with
  morphisms `C.Three`, identity `idThree`, composition `compThreeTwo`,
* for fixed `a b`, a `Bicategory (C.One a b)` whose 1-cells are `C.Two`,
  2-cells are `C.Three`, 1-composition is `compTwoOne`, whiskering is
  `compThreeOne` with identities, and associator/unitors are equality-induced
  (`eqToIso` of `twoOneAssoc`, `twoOneIdLeft`, `twoOneIdRight`).

Every bicategory axiom is proved from the named strict laws `twoOneAssoc`,
`twoOneIdLeft`, `twoOneIdRight`, `threeTwoAssoc`, `threeTwoIdLeft`,
`threeTwoIdRight`, `threeOneAssoc`, `threeOneIdLeft`, `threeOneIdRight`,
`threeOneId`, `interchangeThreeOneTwo`, plus explicit `castThree`/`eqToHom`
bridges. No `TricategoryStruct`, `TricategoryData`, or `TricategoryCells`
appears here. No `Subsingleton` on two- and three-cell carriers, no
placeholders, no custom axioms, no `unsafe`, no `native_decide`.

Nonclaim: 0-composition (`compOne`, `compTwoZero`, `compThreeZero`) and the
tricategory composition pseudofunctor are left to the Struct layer.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x}) {a b : C.Obj}

/-- Weak-wrapper objects: definitionally the strict objects.

The alias unfolds for implicit-argument checking but remains opaque to type-class search. -/
@[implicit_reducible]
public def AsTricategory := C.Obj

/-- 1-cells of the wrapper are strict 1-cells. -/
public instance asTricategoryQuiver : Quiver (AsTricategory C) where
  Hom a b := C.One a b

/-- Hom-category on 2-cells: objects `C.Two f g`, morphisms `C.Three`,
composition `compThreeTwo`. Uses only `threeTwo*`. -/
public instance homTwoCategory {f g : C.One a b} : Category (C.Two f g) where
  Hom α β := C.Three α β
  id α := C.idThree α
  comp Γ Δ := C.compThreeTwo Γ Δ
  id_comp Γ := C.threeTwoIdLeft Γ
  comp_id Γ := C.threeTwoIdRight Γ
  assoc Γ Δ Ε := C.threeTwoAssoc Γ Δ Ε

/-- Hom bicategory on strict 1-cells: 1-cells are `C.Two`, 2-cells `C.Three`,
whiskering via `compThreeOne`, coherence via equality-induced isos.
Proves every `Bicategory` axiom from the named strict laws. -/
public instance homBicategory : Bicategory (C.One a b) where
  Hom f g := C.Two f g
  id f := C.idTwo f
  comp α β := C.compTwoOne α β
  whiskerLeft := fun {_ _ _} α {_ _} Γ => C.compThreeOne (C.idThree α) Γ
  whiskerRight := fun {_ _ _} {_ _} Γ γ => C.compThreeOne Γ (C.idThree γ)
  associator α β γ := eqToIso (C.twoOneAssoc α β γ)
  leftUnitor α := eqToIso (C.twoOneIdLeft α)
  rightUnitor α := eqToIso (C.twoOneIdRight α)
  whiskerLeft_id α β := C.threeOneId α β
  id_whiskerRight α β := C.threeOneId α β
  whiskerLeft_comp := fun {_ _ _} α {_ _ _} Γ Δ => by
    change C.compThreeOne (C.idThree α) (C.compThreeTwo Γ Δ)
      = C.compThreeTwo (C.compThreeOne (C.idThree α) Γ)
          (C.compThreeOne (C.idThree α) Δ)
    have h := C.interchangeThreeOneTwo (C.idThree α) (C.idThree α) Γ Δ
    rw [C.threeTwoIdLeft (C.idThree α)] at h
    exact h.symm
  comp_whiskerRight := fun {_ _ _} {_ _ _} Γ Δ δ => by
    change C.compThreeOne (C.compThreeTwo Γ Δ) (C.idThree δ)
      = C.compThreeTwo (C.compThreeOne Γ (C.idThree δ))
          (C.compThreeOne Δ (C.idThree δ))
    have h := C.interchangeThreeOneTwo Γ Δ (C.idThree δ) (C.idThree δ)
    have hid : C.compThreeTwo (C.idThree δ) (C.idThree δ) = C.idThree δ :=
      C.threeTwoIdLeft (C.idThree δ)
    rw [hid] at h
    exact h.symm
  whisker_exchange := fun {_ _ _} {_ _} {_ _} Γ Δ => by
    change C.compThreeTwo (C.compThreeOne (C.idThree _) Δ)
            (C.compThreeOne Γ (C.idThree _))
        = C.compThreeTwo (C.compThreeOne Γ (C.idThree _))
            (C.compThreeOne (C.idThree _) Δ)
    have h1 := C.interchangeThreeOneTwo (C.idThree _) Γ Δ (C.idThree _)
    have h2 := C.interchangeThreeOneTwo Γ (C.idThree _) (C.idThree _) Δ
    rw [C.threeTwoIdLeft Γ, C.threeTwoIdRight Δ] at h1
    rw [C.threeTwoIdRight Γ, C.threeTwoIdLeft Δ] at h2
    exact h1.trans h2.symm
  id_whiskerLeft := fun {p q} {α β} Γ => by
    change C.compThreeOne (C.idThree (C.idTwo p)) Γ
      = (eqToHom (C.twoOneIdLeft α) ≫ Γ ≫ eqToHom (C.twoOneIdLeft β).symm)
    have hA : C.compTwoOne (C.idTwo p) α = α := C.twoOneIdLeft α
    have hB : C.compTwoOne (C.idTwo p) β = β := C.twoOneIdLeft β
    have hgen : ∀ {f g : C.One a b} {α α' β β' : C.Two f g}
        (h1 : α = α') (h2 : β = β') (X : C.Three α β),
        C.castThree h1 h2 X = (eqToHom h1.symm ≫ X ≫ eqToHom h2) := by
      intro f g α α' β β' h1 h2 X
      cases h1
      cases h2
      simp
    have hstrict : C.castThree hA hB
          (C.compThreeOne (C.idThree (C.idTwo p)) Γ) = Γ :=
      C.threeOneIdLeft Γ
    have hbridge :
        C.castThree hA hB (C.compThreeOne (C.idThree (C.idTwo p)) Γ)
          = (eqToHom hA.symm
              ≫ C.compThreeOne (C.idThree (C.idTwo p)) Γ ≫ eqToHom hB) :=
      hgen hA hB _
    have hcast : (eqToHom hA.symm
            ≫ C.compThreeOne (C.idThree (C.idTwo p)) Γ ≫ eqToHom hB) = Γ :=
      hbridge.symm.trans hstrict
    have hmid : (eqToHom hA
            ≫ (eqToHom hA.symm ≫ C.compThreeOne (C.idThree (C.idTwo p)) Γ
              ≫ eqToHom hB) ≫ eqToHom hB.symm)
        = C.compThreeOne (C.idThree (C.idTwo p)) Γ := by
      simp [Category.assoc]
    rw [hcast] at hmid
    exact hmid.symm
  whiskerRight_id := fun {p q} {α β} Γ => by
    change C.compThreeOne Γ (C.idThree (C.idTwo q))
      = (eqToHom (C.twoOneIdRight α) ≫ Γ ≫ eqToHom (C.twoOneIdRight β).symm)
    have hA : C.compTwoOne α (C.idTwo q) = α := C.twoOneIdRight α
    have hB : C.compTwoOne β (C.idTwo q) = β := C.twoOneIdRight β
    have hgen : ∀ {f g : C.One a b} {α α' β β' : C.Two f g}
        (h1 : α = α') (h2 : β = β') (X : C.Three α β),
        C.castThree h1 h2 X = (eqToHom h1.symm ≫ X ≫ eqToHom h2) := by
      intro f g α α' β β' h1 h2 X
      cases h1
      cases h2
      simp
    have hstrict : C.castThree hA hB
          (C.compThreeOne Γ (C.idThree (C.idTwo q))) = Γ :=
      C.threeOneIdRight Γ
    have hbridge :
        C.castThree hA hB (C.compThreeOne Γ (C.idThree (C.idTwo q)))
          = (eqToHom hA.symm ≫ C.compThreeOne Γ (C.idThree (C.idTwo q))
              ≫ eqToHom hB) :=
      hgen hA hB _
    have hcast : (eqToHom hA.symm ≫ C.compThreeOne Γ (C.idThree (C.idTwo q))
            ≫ eqToHom hB) = Γ :=
      hbridge.symm.trans hstrict
    have hmid : (eqToHom hA
            ≫ (eqToHom hA.symm ≫ C.compThreeOne Γ (C.idThree (C.idTwo q))
              ≫ eqToHom hB) ≫ eqToHom hB.symm)
        = C.compThreeOne Γ (C.idThree (C.idTwo q)) := by
      simp [Category.assoc]
    rw [hcast] at hmid
    exact hmid.symm
  comp_whiskerLeft := fun {_ _ _ _} α β {γ δ} Γ => by
    change C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ
      = (eqToHom (C.twoOneAssoc α β γ)
          ≫ C.compThreeOne (C.idThree α) (C.compThreeOne (C.idThree β) Γ)
          ≫ eqToHom (C.twoOneAssoc α β δ).symm)
    have h1 : C.compTwoOne (C.compTwoOne α β) γ
        = C.compTwoOne α (C.compTwoOne β γ) := C.twoOneAssoc _ _ _
    have h2 : C.compTwoOne (C.compTwoOne α β) δ
        = C.compTwoOne α (C.compTwoOne β δ) := C.twoOneAssoc _ _ _
    have hAssoc := C.threeOneAssoc (C.idThree α) (C.idThree β) Γ
    have hid : C.compThreeOne (C.idThree α) (C.idThree β)
        = C.idThree (C.compTwoOne α β) := C.threeOneId α β
    rw [hid] at hAssoc
    have hgen : ∀ {f g : C.One a b} {α α' β β' : C.Two f g}
        (k1 : α = α') (k2 : β = β') (X : C.Three α β),
        C.castThree k1 k2 X = (eqToHom k1.symm ≫ X ≫ eqToHom k2) := by
      intro f g α α' β β' k1 k2 X
      cases k1
      cases k2
      simp
    have hbridge :
        C.castThree h1 h2 (C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ)
          = (eqToHom h1.symm
              ≫ C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ ≫ eqToHom h2) :=
      hgen h1 h2 _
    rw [hbridge] at hAssoc
    have hcast : (eqToHom h1.symm
            ≫ C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ ≫ eqToHom h2)
        = C.compThreeOne (C.idThree α) (C.compThreeOne (C.idThree β) Γ) :=
      hAssoc
    have hmid : (eqToHom h1
            ≫ (eqToHom h1.symm ≫ C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ
              ≫ eqToHom h2) ≫ eqToHom h2.symm)
        = C.compThreeOne (C.idThree (C.compTwoOne α β)) Γ := by
      simp [Category.assoc]
    rw [hcast] at hmid
    exact hmid.symm
  whiskerRight_comp := fun {_ _ _ _} {α β} Γ γ δ => by
    change C.compThreeOne Γ (C.idThree (C.compTwoOne γ δ))
      = (eqToHom (C.twoOneAssoc α γ δ).symm
          ≫ C.compThreeOne (C.compThreeOne Γ (C.idThree γ)) (C.idThree δ)
          ≫ eqToHom (C.twoOneAssoc β γ δ))
    have h1 : C.compTwoOne (C.compTwoOne α γ) δ
        = C.compTwoOne α (C.compTwoOne γ δ) := C.twoOneAssoc _ _ _
    have h2 : C.compTwoOne (C.compTwoOne β γ) δ
        = C.compTwoOne β (C.compTwoOne γ δ) := C.twoOneAssoc _ _ _
    have hAssoc := C.threeOneAssoc Γ (C.idThree γ) (C.idThree δ)
    have hid : C.compThreeOne (C.idThree γ) (C.idThree δ)
        = C.idThree (C.compTwoOne γ δ) := C.threeOneId γ δ
    have hmid : C.compThreeOne Γ (C.compThreeOne (C.idThree γ) (C.idThree δ))
        = C.compThreeOne Γ (C.idThree (C.compTwoOne γ δ)) := by
      rw [hid]
    rw [hmid] at hAssoc
    have hgen : ∀ {f g : C.One a b} {α α' β β' : C.Two f g}
        (k1 : α = α') (k2 : β = β') (X : C.Three α β),
        C.castThree k1 k2 X = (eqToHom k1.symm ≫ X ≫ eqToHom k2) := by
      intro f g α α' β β' k1 k2 X
      cases k1
      cases k2
      simp
    have hbridge :
        C.castThree h1 h2
            (C.compThreeOne (C.compThreeOne Γ (C.idThree γ)) (C.idThree δ))
          = (eqToHom h1.symm
              ≫ C.compThreeOne (C.compThreeOne Γ (C.idThree γ)) (C.idThree δ)
              ≫ eqToHom h2) :=
      hgen h1 h2 _
    rw [hbridge] at hAssoc
    exact hAssoc.symm
  whisker_assoc := fun {_ _ _ _} α {β γ} Γ δ => by
    change C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ)
      = (eqToHom (C.twoOneAssoc α β δ)
          ≫ C.compThreeOne (C.idThree α) (C.compThreeOne Γ (C.idThree δ))
          ≫ eqToHom (C.twoOneAssoc α γ δ).symm)
    have h1 : C.compTwoOne (C.compTwoOne α β) δ
        = C.compTwoOne α (C.compTwoOne β δ) := C.twoOneAssoc _ _ _
    have h2 : C.compTwoOne (C.compTwoOne α γ) δ
        = C.compTwoOne α (C.compTwoOne γ δ) := C.twoOneAssoc _ _ _
    have hAssoc := C.threeOneAssoc (C.idThree α) Γ (C.idThree δ)
    have hgen : ∀ {f g : C.One a b} {α α' β β' : C.Two f g}
        (k1 : α = α') (k2 : β = β') (X : C.Three α β),
        C.castThree k1 k2 X = (eqToHom k1.symm ≫ X ≫ eqToHom k2) := by
      intro f g α α' β β' k1 k2 X
      cases k1
      cases k2
      simp
    have hbridge :
        C.castThree h1 h2
            (C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ))
          = (eqToHom h1.symm
              ≫ C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ)
              ≫ eqToHom h2) :=
      hgen h1 h2 _
    rw [hbridge] at hAssoc
    have hcast : (eqToHom h1.symm
            ≫ C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ)
            ≫ eqToHom h2)
        = C.compThreeOne (C.idThree α) (C.compThreeOne Γ (C.idThree δ)) :=
      hAssoc
    have hmid : (eqToHom h1
            ≫ (eqToHom h1.symm
              ≫ C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ)
              ≫ eqToHom h2) ≫ eqToHom h2.symm)
        = C.compThreeOne (C.compThreeOne (C.idThree α) Γ) (C.idThree δ) := by
      simp [Category.assoc]
    rw [hcast] at hmid
    exact hmid.symm
  pentagon := fun {_ _ _ _ _} α β γ δ => by
    have hwRgen' : ∀ {p q r : C.One a b} {β β' : C.Two p q}
        (h : β = β') (ε : C.Two q r),
        C.compThreeOne (eqToHom h) (C.idThree ε)
          = eqToHom (congrArg (fun e => C.compTwoOne e ε) h) := by
      intro p q r β β' h ε
      cases h
      exact C.threeOneId _ _
    have hwLgen : ∀ {p q r : C.One a b} (ε : C.Two p q) {β β' : C.Two q r}
        (h : β = β'),
        C.compThreeOne (C.idThree ε) (eqToHom h)
          = eqToHom (congrArg (C.compTwoOne ε ·) h) := by
      intro p q r ε β β' h
      cases h
      exact C.threeOneId _ _
    have h1 : C.compThreeOne (eqToHom (C.twoOneAssoc α β γ)) (C.idThree δ)
        = eqToHom (congrArg (fun e => C.compTwoOne e δ)
            (C.twoOneAssoc α β γ)) :=
      hwRgen' _ _
    have h2 : C.compThreeOne (C.idThree α) (eqToHom (C.twoOneAssoc β γ δ))
        = eqToHom (congrArg (C.compTwoOne α ·) (C.twoOneAssoc β γ δ)) :=
      hwLgen _ _
    change (C.compThreeOne (eqToHom (C.twoOneAssoc α β γ)) (C.idThree δ)
            ≫ eqToHom (C.twoOneAssoc α (C.compTwoOne β γ) δ)
            ≫ C.compThreeOne (C.idThree α) (eqToHom (C.twoOneAssoc β γ δ)))
        = (eqToHom (C.twoOneAssoc (C.compTwoOne α β) γ δ)
            ≫ eqToHom (C.twoOneAssoc α β (C.compTwoOne γ δ)))
    rw [h1, h2]
    simp only [eqToHom_trans]
  triangle := fun {_ _ _} α β => by
    have hwLgen : ∀ {p q r : C.One a b} (ε : C.Two p q) {β β' : C.Two q r}
        (h : β = β'),
        C.compThreeOne (C.idThree ε) (eqToHom h)
          = eqToHom (congrArg (C.compTwoOne ε ·) h) := by
      intro p q r ε β β' h
      cases h
      exact C.threeOneId _ _
    have hwRgen : ∀ {p q r : C.One a b} {β β' : C.Two p q}
        (h : β = β') (ε : C.Two q r),
        C.compThreeOne (eqToHom h) (C.idThree ε)
          = eqToHom (congrArg (fun e => C.compTwoOne e ε) h) := by
      intro p q r β β' h ε
      cases h
      exact C.threeOneId _ _
    change (eqToHom (C.twoOneAssoc α (C.idTwo _) β)
            ≫ C.compThreeOne (C.idThree α) (eqToHom (C.twoOneIdLeft β)))
        = C.compThreeOne (eqToHom (C.twoOneIdRight α)) (C.idThree β)
    rw [hwLgen _ _, hwRgen _ _]
    simp only [eqToHom_trans]

end StrictThreeCategory
end CategoryTheory
