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

public import MathlibExt.CategoryTheory.StrictThreeCategory.Transport
public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Strict-to-weak 0-composition layer (X4 Struct)

For a strict 3-category `C`, this layer installs the 0-composition
pseudofunctor between product hom-bicategories and the resulting
`TricategoryStruct` on the weak wrapper `AsTricategory C`.

* Object action is `C.compOne`.
* 1-cell action is `C.compTwoZero`.
* 2-cell action is `C.compThreeZero`.
* `mapId` is equality-induced from `C.twoZeroId`.
* `mapComp` is equality-induced from `C.interchangeTwo` (symmetric).

All pseudofunctor coherences are proved from the strict 0-laws
`threeZeroId`, `interchangeThreeZeroTwo`, `interchangeThreeZeroOne`,
together with explicit `castThree`/`eqToHom` bridges; associator and unitors
reduce to `eqToHom` via the `compThreeZero`/`whisker` helpers. No
`TricategoryData`, modifications, or final axioms appear here.

Nonclaims: associator/unit adjoint equivalences, pentagon/unit axioms, and
any strict-functor conversion are left to later layers.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open Bicategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

/-- Left whiskering of `eqToHom` is `eqToHom`. -/
private theorem whiskerLeft_eqToHom {a b : C.Obj} {p q r : C.One a b}
    (e : C.Two p q) {α α' : C.Two q r} (k : α = α') :
    C.compThreeOne (C.idThree e) (eqToHom k)
      = eqToHom (congrArg (C.compTwoOne e ·) k) := by
  cases k
  exact C.threeOneId _ _

/-- Right whiskering of `eqToHom` is `eqToHom`. -/
private theorem whiskerRight_eqToHom {a b : C.Obj} {p q r : C.One a b}
    {α α' : C.Two p q} (k : α = α') (e : C.Two q r) :
    C.compThreeOne (eqToHom k) (C.idThree e)
      = eqToHom (congrArg (fun p => C.compTwoOne p e) k) := by
  cases k
  exact C.threeOneId _ _

/-- 0-composition pseudofunctor between product hom-bicategories.

Object action `C.compOne`, 1-cell action `C.compTwoZero`, 2-cell action
`C.compThreeZero`, with equality-induced constraints. -/
public def compPseudofunctor {a b c : C.Obj} :
    ((C.One a b) × (C.One b c)) ⥤ᵖ (C.One a c) where
  obj p := C.compOne p.1 p.2
  map f := C.compTwoZero f.1 f.2
  map₂ η := C.compThreeZero η.1 η.2
  map₂_id := fun f => C.threeZeroId f.1 f.2
  map₂_comp := fun η θ =>
    (C.interchangeThreeZeroTwo η.1 θ.1 η.2 θ.2).symm
  mapId X := eqToIso (C.twoZeroId (f := X.1) (h := X.2))
  mapComp f g := eqToIso ((C.interchangeTwo f.1 f.2 g.1 g.2).symm)
  map₂_whisker_left := fun {X Y Z} f {g h} η => by
    change C.compThreeZero (C.compThreeOne (C.idThree f.1) η.1)
        (C.compThreeOne (C.idThree f.2) η.2)
      = (eqToHom ((C.interchangeTwo f.1 f.2 g.1 g.2).symm) ≫
          C.compThreeOne (C.idThree (C.compTwoZero f.1 f.2))
            (C.compThreeZero η.1 η.2) ≫
          eqToHom (C.interchangeTwo f.1 f.2 h.1 h.2))
    have hA : C.compThreeZero (C.idThree f.1) (C.idThree f.2)
        = C.idThree (C.compTwoZero f.1 f.2) :=
      C.threeZeroId _ _
    have hX0Y : C.compThreeOne
          (C.compThreeZero (C.idThree f.1) (C.idThree f.2))
          (C.compThreeZero η.1 η.2)
        = C.compThreeOne (C.idThree (C.compTwoZero f.1 f.2))
            (C.compThreeZero η.1 η.2) := by
      rw [hA]
    have hInter := C.interchangeThreeZeroOne
      (C.idThree f.1) η.1 (C.idThree f.2) η.2
    have hBridge := castThree_eqToHom C
      (C.interchangeTwo f.1 f.2 g.1 g.2) (C.interchangeTwo f.1 f.2 h.1 h.2)
      (C.compThreeOne (C.idThree (C.compTwoZero f.1 f.2))
        (C.compThreeZero η.1 η.2))
    rw [hX0Y] at hInter
    rw [← hInter, hBridge]
  map₂_whisker_right := fun {X Y Z} {f g} η (h : Y ⟶ Z) => by
    change C.compThreeZero (C.compThreeOne η.1 (C.idThree h.1))
        (C.compThreeOne η.2 (C.idThree h.2))
      = (eqToHom ((C.interchangeTwo f.1 f.2 h.1 h.2).symm) ≫
          C.compThreeOne (C.compThreeZero η.1 η.2)
            (C.idThree (C.compTwoZero h.1 h.2)) ≫
          eqToHom (C.interchangeTwo g.1 g.2 h.1 h.2))
    have hA : C.compThreeZero (C.idThree h.1) (C.idThree h.2)
        = C.idThree (C.compTwoZero h.1 h.2) :=
      C.threeZeroId _ _
    have hX0Y : C.compThreeOne
          (C.compThreeZero η.1 η.2)
          (C.compThreeZero (C.idThree h.1) (C.idThree h.2))
        = C.compThreeOne (C.compThreeZero η.1 η.2)
            (C.idThree (C.compTwoZero h.1 h.2)) := by
      rw [hA]
    have hInter := C.interchangeThreeZeroOne
      η.1 (C.idThree h.1) η.2 (C.idThree h.2)
    have hBridge := castThree_eqToHom C
      (C.interchangeTwo f.1 f.2 h.1 h.2) (C.interchangeTwo g.1 g.2 h.1 h.2)
      (C.compThreeOne (C.compThreeZero η.1 η.2)
        (C.idThree (C.compTwoZero h.1 h.2)))
    rw [hX0Y] at hInter
    rw [← hInter, hBridge]
  map₂_associator := fun f g h => by
    change C.compThreeZero (eqToHom (C.twoOneAssoc f.1 g.1 h.1))
        (eqToHom (C.twoOneAssoc f.2 g.2 h.2))
      = (eqToHom ((C.interchangeTwo (C.compTwoOne f.1 g.1)
            (C.compTwoOne f.2 g.2) h.1 h.2).symm) ≫
          C.compThreeOne
            (eqToHom ((C.interchangeTwo f.1 f.2 g.1 g.2).symm))
            (C.idThree (C.compTwoZero h.1 h.2)) ≫
          eqToHom (C.twoOneAssoc (C.compTwoZero f.1 f.2)
            (C.compTwoZero g.1 g.2) (C.compTwoZero h.1 h.2)) ≫
          C.compThreeOne (C.idThree (C.compTwoZero f.1 f.2))
            (eqToHom (C.interchangeTwo g.1 g.2 h.1 h.2)) ≫
          eqToHom (C.interchangeTwo f.1 f.2
            (C.compTwoOne g.1 h.1) (C.compTwoOne g.2 h.2)))
    simp only [eqToHom_trans,
      whiskerLeft_eqToHom C, whiskerRight_eqToHom C,
      C.compThreeZero_eqToHom]
  map₂_left_unitor := fun {X Y} f => by
    change C.compThreeZero (eqToHom (C.twoOneIdLeft f.1))
        (eqToHom (C.twoOneIdLeft f.2))
      = (eqToHom ((C.interchangeTwo (C.idTwo X.1) (C.idTwo X.2)
            f.1 f.2).symm) ≫
          C.compThreeOne (eqToHom (C.twoZeroId (f := X.1) (h := X.2)))
            (C.idThree (C.compTwoZero f.1 f.2)) ≫
          eqToHom (C.twoOneIdLeft (C.compTwoZero f.1 f.2)))
    simp only [eqToHom_trans, whiskerRight_eqToHom C,
      C.compThreeZero_eqToHom]
  map₂_right_unitor := fun {X Y} f => by
    change C.compThreeZero (eqToHom (C.twoOneIdRight f.1))
        (eqToHom (C.twoOneIdRight f.2))
      = (eqToHom ((C.interchangeTwo f.1 f.2
            (C.idTwo Y.1) (C.idTwo Y.2)).symm) ≫
          C.compThreeOne (C.idThree (C.compTwoZero f.1 f.2))
            (eqToHom (C.twoZeroId (f := Y.1) (h := Y.2))) ≫
          eqToHom (C.twoOneIdRight (C.compTwoZero f.1 f.2)))
    simp only [eqToHom_trans, whiskerLeft_eqToHom C,
      C.compThreeZero_eqToHom]

/-- Identity 1-cell projection for the struct layer. -/
public def structId (a : AsTricategory C) : a ⟶ a :=
  C.idOne a

/-- 0-composition on 1-cells. -/
public def structCompOne {a b c : AsTricategory C}
    (f : C.One a b) (g : C.One b c) : C.One a c :=
  C.compOne f g

/-- 0-composition on 2-cells. -/
public def structCompTwoZero {a b c : AsTricategory C}
    {f g : C.One a b} {h k : C.One b c}
    (α : C.Two f g) (β : C.Two h k) :
    C.Two (C.compOne f h) (C.compOne g k) :=
  C.compTwoZero α β

/-- 0-composition on 3-cells. -/
public def structCompThreeZero {a b c : AsTricategory C}
    {f g : C.One a b} {h k : C.One b c}
    {α β : C.Two f g} {γ δ : C.Two h k}
    (Γ : C.Three α β) (Δ : C.Three γ δ) :
    C.Three (C.compTwoZero α γ) (C.compTwoZero β δ) :=
  C.compThreeZero Γ Δ

/-- `TricategoryStruct` on the weak wrapper with strict 0-composition. -/
public instance structTricategoryStruct : TricategoryStruct (AsTricategory C) where
  homBicategory a b := homBicategory C (a := a) (b := b)
  id' a := C.idOne a
  comp' := fun {a b c} => compPseudofunctor C (a := a) (b := b) (c := c)

end StrictThreeCategory
end CategoryTheory
