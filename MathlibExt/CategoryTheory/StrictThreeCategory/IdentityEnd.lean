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

public import MathlibExt.CategoryTheory.StrictThreeCategory.EckmannHilton
public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Hom
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Strict identity-end symmetric category (canonical instances)

For an arbitrary strict 3-category `C` and object `a`, the 2-loops
`s : C.Two (C.idOne a) (C.idOne a)` with 3-cells as morphisms carry the
canonical monoidal category structure via `EndMonoidal (C.idOne a)` in the
`AsTricategory` hom bicategory (`homBicategory` plus Mathlib `EndMonoidal`).
The category, object tensor, unit, whiskerings, associator, and unitors are
definitionally the strict 1-composition data (`compTwoOne`, `compThreeOne`
with identities, equality-induced coherence); only tensor morphisms need the
propositional bridge `identityEnd_tensorHom_eq_compThreeOne`
(`f ⊗ₘ g = C.compThreeOne f g`). No competing global `Category` or
`MonoidalCategory` instance is installed on the raw carrier; compatibility
names `identityEndCategory`, `identityEndMonoidalStruct`, and
`identityEndMonoidal` are non-instance abbrevs pointing at the canonical
inferred structures. The canonical tensor projections are `identityEndTensor`
and `identityEndTensorMor`. The Eckmann--Hilton commutativity
`eckmannHilton_comm` induces a braiding, proved symmetric from strict 3-cell
interchange, unit, and associativity laws. No subsingleton collapse,
groupoid inverses, or tricategory obstruction is claimed.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open MonoidalCategory

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x}) (a : C.Obj)

/-- Canonical carrier: endomorphisms of the identity 1-cell in the
`AsTricategory` hom bicategory, via Mathlib `EndMonoidal`. This is
definitionally `C.Two (C.idOne a) (C.idOne a)`. -/
abbrev identityEndCarrier : Type w :=
  EndMonoidal (C.idOne a : C.One a a)

/-- Compatibility name (non-instance): canonical hom-category on 2-loops,
definitionally `homTwoCategory`. Instance resolution uses the canonical
`Category (identityEndCarrier C a)` from `EndMonoidal`, not this abbrev. -/
abbrev identityEndCategory : Category (identityEndCarrier C a) :=
  inferInstance

/-- Compatibility name (non-instance): canonical monoidal structure data on
the identity-end carrier, inferred from `EndMonoidal`. Not installed as a
global instance; instance resolution uses the canonical structure. -/
abbrev identityEndMonoidalStruct : MonoidalCategoryStruct (identityEndCarrier C a) :=
  inferInstance

/-- Compatibility name (non-instance): canonical monoidal category on the
identity-end carrier, inferred from `EndMonoidal`. Not installed as a
separate global instance; instance resolution uses the canonical instance. -/
abbrev identityEndMonoidal : MonoidalCategory (identityEndCarrier C a) :=
  inferInstance

/-- Bridge: `eqToHom` equals a one-layer transport of the identity 3-cell. -/
theorem identityEnd_eqToHom_eq_castThree {X Y : C.Two (C.idOne a) (C.idOne a)}
    (h : X = Y) :
    eqToHom h = C.castThree rfl h (C.idThree X) := by
  subst h
  rfl

/-- Bridge: post-composing with `eqToHom` equals a one-layer target transport. -/
theorem identityEnd_comp_eqToHom_eq_castThree {X Y Y' : C.Two (C.idOne a) (C.idOne a)}
    (F : C.Three X Y) (h : Y = Y') :
    F ≫ eqToHom h = C.castThree rfl h F := by
  subst h
  exact C.threeTwoIdRight F

/-- Bridge: pre-composing with `eqToHom` equals a one-layer source transport. -/
theorem identityEnd_eqToHom_comp_eq_castThree {X X' Y : C.Two (C.idOne a) (C.idOne a)}
    (h : X = X') (G : C.Three X' Y) :
    eqToHom h ≫ G = C.castThree h.symm rfl G := by
  subst h
  exact C.threeTwoIdLeft G

/-- Whiskering an `eqToHom` on the right stays an `eqToHom`.
Whiskerings are definitionally the strict `compThreeOne` data, so the strict
`threeOneId` closes the goal. -/
theorem identityEnd_whiskerRight_eqToHom {X₁ Y₁ : identityEndCarrier C a}
    (Z : identityEndCarrier C a) (h : X₁ = Y₁) :
    (eqToHom h) ▷ Z =
      eqToHom (congrArg (fun W => C.compTwoOne W Z) h) := by
  subst h
  exact C.threeOneId _ _

/-- Whiskering an `eqToHom` on the left stays an `eqToHom`.
Whiskerings are definitionally the strict `compThreeOne` data. -/
theorem identityEnd_whiskerLeft_eqToHom (X : identityEndCarrier C a)
    {Y₁ Y₂ : identityEndCarrier C a} (h : Y₁ = Y₂) :
    X ◁ (eqToHom h) =
      eqToHom (congrArg (fun W => C.compTwoOne X W) h) := by
  subst h
  exact C.threeOneId _ _

/-- Canonical bridge: the `EndMonoidal` tensor of morphisms equals strict
1-composition of 3-cells. Only this morphism-level equality is propositional;
objects, units, whiskerings, associator, and unitors are definitionally the
strict data. Proved from `tensorHom_def`, interchange, and 2-composition
unit laws. -/
theorem identityEnd_tensorHom_eq_compThreeOne
    {X₁ Y₁ X₂ Y₂ : identityEndCarrier C a}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = C.compThreeOne f g := by
  rw [MonoidalCategory.tensorHom_def]
  have hInter := C.interchangeThreeOneTwo f (C.idThree Y₁)
    (C.idThree X₂) g
  have hDef : (f ▷ X₂) ≫ (Y₁ ◁ g) =
      C.compThreeTwo (C.compThreeOne f (C.idThree X₂))
        (C.compThreeOne (C.idThree Y₁) g) := rfl
  rw [hDef, hInter, C.threeTwoIdRight, C.threeTwoIdLeft]

/-- Tensor of two `eqToHom`s stays an `eqToHom`, proved through the canonical
bridge plus strict `threeOneId`. -/
theorem identityEnd_tensorHom_eqToHom {X₁ Y₁ X₂ Y₂ : identityEndCarrier C a}
    (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    (eqToHom h₁) ⊗ₘ (eqToHom h₂) =
      eqToHom (congrArg₂ (fun W₁ W₂ => C.compTwoOne W₁ W₂) h₁ h₂) := by
  subst h₁
  subst h₂
  rw [identityEnd_tensorHom_eq_compThreeOne]
  exact C.threeOneId _ _

/-- Unit 2-loop: identity 2-cell on the identity 1-cell, as an element of the
canonical carrier. Definitionally `𝟙_ (identityEndCarrier C a)`. -/
def identityEndUnit : identityEndCarrier C a :=
  C.idTwo (C.idOne a)

/-- Braiding isomorphism induced by Eckmann--Hilton commutativity, on the
canonical carrier. -/
def identityEndBraiding (X Y : identityEndCarrier C a) :
    X ⊗ Y ≅ Y ⊗ X :=
  eqToIso (C.eckmannHilton_comm X Y)

/-- Canonical tensor projection on objects: 1-composition of 2-loops,
definitionally `C.compTwoOne`. -/
def identityEndTensor (X Y : identityEndCarrier C a) :
    identityEndCarrier C a :=
  C.compTwoOne X Y

/-- Canonical tensor projection on morphisms: 1-composition of 3-cells,
definitionally `C.compThreeOne`. -/
def identityEndTensorMor {X Y Z W : identityEndCarrier C a}
    (f : X ⟶ Y) (g : Z ⟶ W) : (X ⊗ Z) ⟶ (Y ⊗ W) :=
  C.compThreeOne f g

/-- Reverse bridge: strict 1-composition equals the canonical tensor, for
downstream clients that produce `C.compThreeOne` and need `⊗ₘ`. -/
theorem identityEndTensorMor_eq_tensorHom {X Y Z W : identityEndCarrier C a}
    (f : X ⟶ Y) (g : Z ⟶ W) :
    C.compThreeOne f g = f ⊗ₘ g :=
  (identityEnd_tensorHom_eq_compThreeOne C a f g).symm

/-- Canonical braiding projection as a morphism, definitionally
`(identityEndBraiding C a X Y).hom`. -/
def identityEndBraidingMor (X Y : identityEndCarrier C a) :
    (X ⊗ Y) ⟶ (Y ⊗ X) :=
  (identityEndBraiding C a X Y).hom

/-- Strict `0`-composition of identity-end 3-cells is heterogeneously the
canonical tensor morphism, hence strict `1`-composition. -/
theorem identityEnd_compThreeZero_heq_compThreeOne
    {s t u v : C.Two (C.idOne a) (C.idOne a)}
    (Gamma : C.Three s t) (Delta : C.Three u v) :
    HEq (C.compThreeZero Gamma Delta) (C.compThreeOne Gamma Delta) := by
  have castThree_heq : ∀ {f g : C.One a a} {α α' β β' : C.Two f g}
      (hα : α = α') (hβ : β = β') (X : C.Three α β),
      HEq (C.castThree hα hβ X) X := by
    intro f g α α' β β' hα hβ X
    cases hα
    cases hβ
    exact HEq.rfl
  have stripBoth : ∀ {f f' g g' : C.One a a} (hf : f = f') (hg : g = g')
      {α β : C.Two f g} (X : C.Three α β)
      {A B : C.Two f' g'} (e1 : C.castTwo hf hg α = A)
      (e2 : C.castTwo hf hg β = B),
      HEq (C.castThree e1 e2 (C.castThreeOver hf hg X)) X := by
    intro f f' g g' hf hg α β X A B e1 e2
    cases hf
    cases hg
    cases e1
    cases e2
    exact HEq.rfl
  have castTwo_heq : ∀ {f f' g g' : C.One a a} (hf : f = f') (hg : g = g')
      {α : C.Two f g}, HEq (C.castTwo hf hg α) α := by
    intro f f' g g' hf hg α
    cases hf
    cases hg
    exact HEq.rfl
  have hCongOneDiff : ∀ {f f' g g' h h' : C.One a a}
      (hf : f = f') (hg : g = g') (hh : h = h')
      {α β : C.Two f g} {γ δ : C.Two g h}
      {α' β' : C.Two f' g'} {γ' δ' : C.Two g' h'}
      (hα : HEq α α') (hβ : HEq β β')
      (hγ : HEq γ γ') (hδ : HEq δ δ')
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
      (hX : HEq X X') (hY : HEq Y Y'),
      HEq (C.compThreeOne X Y) (C.compThreeOne X' Y') := by
    intro f f' g g' h h' hf hg hh α β γ δ α' β' γ' δ'
      hα hβ hγ hδ X Y X' Y' hX hY
    cases hf
    cases hg
    cases hh
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  have hCongZero : ∀ {x y z : C.Obj} {f g : C.One x y} {h k : C.One y z}
      {α β : C.Two f g} {γ δ : C.Two h k}
      {α' β' : C.Two f g} {γ' δ' : C.Two h k}
      (hα : HEq α α') (hβ : HEq β β')
      (hγ : HEq γ γ') (hδ : HEq δ δ')
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
      (hX : HEq X X') (hY : HEq Y Y'),
      HEq (C.compThreeZero X Y) (C.compThreeZero X' Y') := by
    intro x y z f g h k α β γ δ α' β' γ' δ' hα hβ hγ hδ X Y X' Y' hX hY
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  apply HEq.symm
  have eU1 : C.castThree (C.twoZeroIdRight s) (C.twoZeroIdRight t)
      (C.castThreeOver (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a))
        (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))) = Gamma :=
    C.threeZeroIdRight Gamma
  have eU2 : C.castThree (C.twoZeroIdLeft u) (C.twoZeroIdLeft v)
      (C.castThreeOver (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta)) = Delta :=
    C.threeZeroIdLeft Delta
  have hArg1 : HEq Gamma
      (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a)))) :=
    (heq_of_eq eU1.symm).trans
      (stripBoth (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)) _ _ _)
  have hArg2 : HEq Delta
      (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta) :=
    (heq_of_eq eU2.symm).trans
      (stripBoth (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)) _ _ _)
  have hb1 : HEq s (C.compTwoZero s (C.idTwo (C.idOne a))) :=
    (heq_of_eq (C.twoZeroIdRight s)).symm.trans
      (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
  have hb2 : HEq t (C.compTwoZero t (C.idTwo (C.idOne a))) :=
    (heq_of_eq (C.twoZeroIdRight t)).symm.trans
      (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
  have hb3 : HEq u (C.compTwoZero (C.idTwo (C.idOne a)) u) :=
    (heq_of_eq (C.twoZeroIdLeft u)).symm.trans
      (castTwo_heq (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)))
  have hb4 : HEq v (C.compTwoZero (C.idTwo (C.idOne a)) v) :=
    (heq_of_eq (C.twoZeroIdLeft v)).symm.trans
      (castTwo_heq (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)))
  have hpad : HEq (C.compThreeOne Gamma Delta)
      (C.compThreeOne
        (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta)) :=
    hCongOneDiff (f := C.idOne a) (g := C.idOne a) (h := C.idOne a)
      (f' := C.compOne (C.idOne a) (C.idOne a))
      (g' := C.compOne (C.idOne a) (C.idOne a))
      (h' := C.compOne (C.idOne a) (C.idOne a))
      (hf := (C.oneIdLeft (C.idOne a)).symm)
      (hg := (C.oneIdLeft (C.idOne a)).symm)
      (hh := (C.oneIdLeft (C.idOne a)).symm)
      (α := s) (β := t) (γ := u) (δ := v)
      (α' := C.compTwoZero s (C.idTwo (C.idOne a)))
      (β' := C.compTwoZero t (C.idTwo (C.idOne a)))
      (γ' := C.compTwoZero (C.idTwo (C.idOne a)) u)
      (δ' := C.compTwoZero (C.idTwo (C.idOne a)) v)
      (X := Gamma) (Y := Delta)
      (X' := C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))
      (Y' := C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta)
      hb1 hb2 hb3 hb4 hArg1 hArg2
  have hwrap : HEq
      (C.compThreeOne
        (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta))
      (C.castThree
        (C.interchangeTwo s (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) u)
        (C.interchangeTwo t (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) v)
        (C.compThreeOne
          (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta))) :=
    (castThree_heq _ _ _).symm
  have hinter : HEq
      (C.castThree
        (C.interchangeTwo s (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) u)
        (C.interchangeTwo t (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) v)
        (C.compThreeOne
          (C.compThreeZero Gamma (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Delta)))
      (C.compThreeZero
        (C.compThreeOne Gamma (C.idThree (C.idTwo (C.idOne a))))
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Delta)) :=
    heq_of_eq (C.interchangeThreeZeroOne Gamma
      (C.idThree (C.idTwo (C.idOne a)))
      (C.idThree (C.idTwo (C.idOne a))) Delta)
  have hC1 : HEq
      (C.compThreeOne Gamma (C.idThree (C.idTwo (C.idOne a)))) Gamma :=
    (castThree_heq _ _ _).symm.trans (heq_of_eq (C.threeOneIdRight Gamma))
  have hC2 : HEq
      (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Delta) Delta :=
    (castThree_heq _ _ _).symm.trans (heq_of_eq (C.threeOneIdLeft Delta))
  have hcollapse : HEq
      (C.compThreeZero
        (C.compThreeOne Gamma (C.idThree (C.idTwo (C.idOne a))))
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Delta))
      (C.compThreeZero Gamma Delta) :=
    hCongZero
      (heq_of_eq (C.twoOneIdRight s))
      (heq_of_eq (C.twoOneIdRight t))
      (heq_of_eq (C.twoOneIdLeft u))
      (heq_of_eq (C.twoOneIdLeft v)) hC1 hC2
  exact hpad.trans (hwrap.trans (hinter.trans hcollapse))

/-- Right whiskering commutes up to the braiding transports.

For `s₁` a 2-loop and `Δ : s₂ → t₂`, transporting
`id s₁ ⊗ Δ` along `eckmannHilton_comm` on both boundaries gives
`Δ ⊗ id s₁`. The proof pads with the unit 3-cell `E`, swaps
0- and 1-composition via `interchangeThreeZeroOne`, and collapses
units via `threeZeroIdLeft/Right` and `threeOneIdLeft/Right`. -/
theorem identityEnd_whiskerRight_comm
    (s₁ s₂ t₂ : C.Two (C.idOne a) (C.idOne a))
    (Δ : C.Three s₂ t₂) :
    C.castThree (C.eckmannHilton_comm s₁ s₂)
      (C.eckmannHilton_comm s₁ t₂)
      (C.compThreeOne (C.idThree s₁) Δ) =
      C.compThreeOne Δ (C.idThree s₁) := by
  -- Heterogeneous transport eliminators: every `castThree`/`castThreeOver`
  -- is `HEq`-transparent, proved by `cases` on variable-side witnesses.
  have castThree_heq : ∀ {f g : C.One a a} {α α' β β' : C.Two f g}
      (hα : α = α') (hβ : β = β') (X : C.Three α β),
      HEq (C.castThree hα hβ X) X := by
    intro f g α α' β β' hα hβ X
    cases hα
    cases hβ
    exact HEq.rfl
  -- Fused strip for a 1-composite of doubly-transported cells: every
  -- witness has a variable side, so `cases` reduces both sides to the bare
  -- composite and `HEq.rfl` closes it. This replaces separate
  -- distributivity rewrites, which cannot fire forward on composed witnesses.
  have stripCompOne : ∀ {p p' q q' r r' : C.One a a}
      (hf : p = p') (hg : q = q') (hh : r = r')
      {α β : C.Two p q} {γ δ : C.Two q r}
      (X1 : C.Three α β) (X2 : C.Three γ δ)
      {A B : C.Two p' q'} {Cc D : C.Two q' r'}
      (e1 : C.castTwo hf hg α = A) (e2 : C.castTwo hf hg β = B)
      (e3 : C.castTwo hg hh γ = Cc) (e4 : C.castTwo hg hh δ = D),
      HEq (C.compThreeOne
        (C.castThree e1 e2 (C.castThreeOver hf hg X1))
        (C.castThree e3 e4 (C.castThreeOver hg hh X2)))
        (C.compThreeOne X1 X2) := by
    intro p p' q q' r r' hf hg hh α β γ δ X1 X2 A B Cc D e1 e2 e3 e4
    cases hf
    cases hg
    cases hh
    cases e1
    cases e2
    cases e3
    cases e4
    exact HEq.rfl
  have stripBoth : ∀ {f f' g g' : C.One a a} (hf : f = f') (hg : g = g')
      {α β : C.Two f g} (X : C.Three α β)
      {A B : C.Two f' g'} (e1 : C.castTwo hf hg α = A) (e2 : C.castTwo hf hg β = B),
      HEq (C.castThree e1 e2 (C.castThreeOver hf hg X)) X := by
    intro f f' g g' hf hg α β X A B e1 e2
    cases hf
    cases hg
    cases e1
    cases e2
    exact HEq.rfl
  have castTwo_heq : ∀ {f f' g g' : C.One a a} (hf : f = f') (hg : g = g')
      {α : C.Two f g}, HEq (C.castTwo hf hg α) α := by
    intro f f' g g' hf hg α
    cases hf
    cases hg
    exact HEq.rfl
  have hCongOne : ∀ {f g h : C.One a a}
      {α β : C.Two f g} {γ δ : C.Two g h}
      {α' β' : C.Two f g} {γ' δ' : C.Two g h}
      (hα : HEq α α') (hβ : HEq β β') (hγ : HEq γ γ') (hδ : HEq δ δ')
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
      (hX : HEq X X') (hY : HEq Y Y'),
      HEq (C.compThreeOne X Y) (C.compThreeOne X' Y') := by
    intro f g h α β γ δ α' β' γ' δ' hα hβ hγ hδ X Y X' Y' hX hY
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  -- Cross-boundary 1-composition congruence: the two sides may live over
  -- different 1-cells (0-padding moves `idOne` to `compOne`), so the
  -- 1-cell equalities are explicit and cased first.
  have hCongOneDiff : ∀ {f f' g g' h h' : C.One a a}
      (hf : f = f') (hg : g = g') (hh : h = h')
      {α β : C.Two f g} {γ δ : C.Two g h}
      {α' β' : C.Two f' g'} {γ' δ' : C.Two g' h'}
      (hα : HEq α α') (hβ : HEq β β') (hγ : HEq γ γ') (hδ : HEq δ δ')
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
      (hX : HEq X X') (hY : HEq Y Y'),
      HEq (C.compThreeOne X Y) (C.compThreeOne X' Y') := by
    intro f f' g g' h h' hf hg hh α β γ δ α' β' γ' δ' hα hβ hγ hδ X Y X' Y' hX hY
    cases hf
    cases hg
    cases hh
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  have hCongZero : ∀ {x y z : C.Obj} {f g : C.One x y} {h k : C.One y z}
      {α β : C.Two f g} {γ δ : C.Two h k}
      {α' β' : C.Two f g} {γ' δ' : C.Two h k}
      (hα : HEq α α') (hβ : HEq β β') (hγ : HEq γ γ') (hδ : HEq δ δ')
      {X : C.Three α β} {Y : C.Three γ δ}
      {X' : C.Three α' β'} {Y' : C.Three γ' δ'}
      (hX : HEq X X') (hY : HEq Y Y'),
      HEq (C.compThreeZero X Y) (C.compThreeZero X' Y') := by
    intro x y z f g h k α β γ δ α' β' γ' δ' hα hβ hγ hδ X Y X' Y' hX hY
    cases hα
    cases hβ
    cases hγ
    cases hδ
    cases hX
    cases hY
    exact HEq.rfl
  -- General 3-cell Eckmann--Hilton comparison: a 0-composite is
  -- heterogeneously equal to the 1-composite of the same cells, proved by
  -- 0-padding, interchange, and 1-unit collapse, all under `HEq`.
  have hCrossGen : ∀ {s t u v : C.Two (C.idOne a) (C.idOne a)}
      (Γ : C.Three s t) (Δ' : C.Three u v),
      HEq (C.compThreeZero Γ Δ') (C.compThreeOne Γ Δ') := by
    intro s t u v Γ Δ'
    apply HEq.symm
    have eU1 : C.castThree (C.twoZeroIdRight s) (C.twoZeroIdRight t)
        (C.castThreeOver (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a))
          (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))) = Γ :=
      C.threeZeroIdRight Γ
    have eU2 : C.castThree (C.twoZeroIdLeft u) (C.twoZeroIdLeft v)
        (C.castThreeOver (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ')) = Δ' :=
      C.threeZeroIdLeft Δ'
    have hArg1 : HEq Γ
        (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a)))) :=
      (heq_of_eq eU1.symm).trans
        (stripBoth (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)) _ _ _)
    have hArg2 : HEq Δ'
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ') :=
      (heq_of_eq eU2.symm).trans
        (stripBoth (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)) _ _ _)
    have hb1 : HEq s (C.compTwoZero s (C.idTwo (C.idOne a))) :=
      (heq_of_eq (C.twoZeroIdRight s)).symm.trans
        (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
    have hb2 : HEq t (C.compTwoZero t (C.idTwo (C.idOne a))) :=
      (heq_of_eq (C.twoZeroIdRight t)).symm.trans
        (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
    have hb3 : HEq u (C.compTwoZero (C.idTwo (C.idOne a)) u) :=
      (heq_of_eq (C.twoZeroIdLeft u)).symm.trans
        (castTwo_heq (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)))
    have hb4 : HEq v (C.compTwoZero (C.idTwo (C.idOne a)) v) :=
      (heq_of_eq (C.twoZeroIdLeft v)).symm.trans
        (castTwo_heq (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)))
    have hpad : HEq (C.compThreeOne Γ Δ')
        (C.compThreeOne
          (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ')) :=
      hCongOneDiff (f := C.idOne a) (g := C.idOne a) (h := C.idOne a)
        (f' := C.compOne (C.idOne a) (C.idOne a))
        (g' := C.compOne (C.idOne a) (C.idOne a))
        (h' := C.compOne (C.idOne a) (C.idOne a))
        (hf := (C.oneIdLeft (C.idOne a)).symm)
        (hg := (C.oneIdLeft (C.idOne a)).symm)
        (hh := (C.oneIdLeft (C.idOne a)).symm)
        (α := s) (β := t) (γ := u) (δ := v)
        (α' := C.compTwoZero s (C.idTwo (C.idOne a)))
        (β' := C.compTwoZero t (C.idTwo (C.idOne a)))
        (γ' := C.compTwoZero (C.idTwo (C.idOne a)) u)
        (δ' := C.compTwoZero (C.idTwo (C.idOne a)) v)
        (X := Γ) (Y := Δ')
        (X' := C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))
        (Y' := C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ')
        hb1 hb2 hb3 hb4 hArg1 hArg2
    have hwrap2 : HEq
        (C.compThreeOne
          (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ'))
        (C.castThree
          (C.interchangeTwo s (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) u)
          (C.interchangeTwo t (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) v)
          (C.compThreeOne
            (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))
            (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ'))) :=
      (castThree_heq _ _ _).symm
    have hinter2 : HEq
        (C.castThree
          (C.interchangeTwo s (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) u)
          (C.interchangeTwo t (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) v)
          (C.compThreeOne
            (C.compThreeZero Γ (C.idThree (C.idTwo (C.idOne a))))
            (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) Δ')))
        (C.compThreeZero
          (C.compThreeOne Γ (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ')) :=
      heq_of_eq (C.interchangeThreeZeroOne Γ
        (C.idThree (C.idTwo (C.idOne a)))
        (C.idThree (C.idTwo (C.idOne a))) Δ')
    have hC1 : HEq (C.compThreeOne Γ (C.idThree (C.idTwo (C.idOne a)))) Γ :=
      (castThree_heq _ _ _).symm.trans (heq_of_eq (C.threeOneIdRight Γ))
    have hC2 : HEq (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ') Δ' :=
      (castThree_heq _ _ _).symm.trans (heq_of_eq (C.threeOneIdLeft Δ'))
    have hcollapse : HEq
        (C.compThreeZero
          (C.compThreeOne Γ (C.idThree (C.idTwo (C.idOne a))))
          (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ'))
        (C.compThreeZero Γ Δ') :=
      hCongZero
        (heq_of_eq (C.twoOneIdRight s))
        (heq_of_eq (C.twoOneIdRight t))
        (heq_of_eq (C.twoOneIdLeft u))
        (heq_of_eq (C.twoOneIdLeft v))
        hC1 hC2
    exact HEq.trans (HEq.trans (HEq.trans hpad hwrap2) hinter2) hcollapse
  -- Expand the whiskered factors with 0-padding.
  have eW1 : C.castThree (C.twoZeroIdLeft s₁) (C.twoZeroIdLeft s₁)
      (C.castThreeOver (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a)))
          (C.idThree s₁))) = C.idThree s₁ :=
    C.threeZeroIdLeft (C.idThree s₁)
  have eW2 : C.castThree (C.twoZeroIdRight s₂) (C.twoZeroIdRight t₂)
      (C.castThreeOver (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a))
        (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a))))) = Δ :=
    C.threeZeroIdRight Δ
  have hM1 : HEq (C.idThree s₁)
      (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁)) :=
    (heq_of_eq eW1.symm).trans
      (stripBoth (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)) _ _ _)
  have hM2 : HEq Δ
      (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a)))) :=
    (heq_of_eq eW2.symm).trans
      (stripBoth (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)) _ _ _)
  have hm1 : HEq s₁ (C.compTwoZero (C.idTwo (C.idOne a)) s₁) :=
    (heq_of_eq (C.twoZeroIdLeft s₁)).symm.trans
      (castTwo_heq (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a)))
  have hm3 : HEq s₂ (C.compTwoZero s₂ (C.idTwo (C.idOne a))) :=
    (heq_of_eq (C.twoZeroIdRight s₂)).symm.trans
      (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
  have hm4 : HEq t₂ (C.compTwoZero t₂ (C.idTwo (C.idOne a))) :=
    (heq_of_eq (C.twoZeroIdRight t₂)).symm.trans
      (castTwo_heq (C.oneIdRight (C.idOne a)) (C.oneIdRight (C.idOne a)))
  have hMpad : HEq (C.compThreeOne (C.idThree s₁) Δ)
      (C.compThreeOne
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁))
        (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a))))) :=
    hCongOneDiff
      (hf := (C.oneIdLeft (C.idOne a)).symm)
      (hg := (C.oneIdLeft (C.idOne a)).symm)
      (hh := (C.oneIdLeft (C.idOne a)).symm)
      hm1 hm1 hm3 hm4 hM1 hM2
  -- Strip the outer braiding transports, swap via interchange, cross to the
  -- 1-composite, and collapse the unit factors.
  have hMstrip : HEq
      (C.castThree (C.eckmannHilton_comm s₁ s₂) (C.eckmannHilton_comm s₁ t₂)
        (C.compThreeOne (C.idThree s₁) Δ))
      (C.compThreeOne
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁))
        (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a))))) :=
    (castThree_heq _ _ _).trans hMpad
  have hMwrap : HEq
      (C.compThreeOne
        (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁))
        (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a)))))
      (C.castThree
        (C.interchangeTwo (C.idTwo (C.idOne a)) s₁ s₂ (C.idTwo (C.idOne a)))
        (C.interchangeTwo (C.idTwo (C.idOne a)) s₁ t₂ (C.idTwo (C.idOne a)))
        (C.compThreeOne
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁))
          (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a)))))) :=
    (castThree_heq _ _ _).symm
  have hMinter : HEq
      (C.castThree
        (C.interchangeTwo (C.idTwo (C.idOne a)) s₁ s₂ (C.idTwo (C.idOne a)))
        (C.interchangeTwo (C.idTwo (C.idOne a)) s₁ t₂ (C.idTwo (C.idOne a)))
        (C.compThreeOne
          (C.compThreeZero (C.idThree (C.idTwo (C.idOne a))) (C.idThree s₁))
          (C.compThreeZero Δ (C.idThree (C.idTwo (C.idOne a))))))
      (C.compThreeZero
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ)
        (C.compThreeOne (C.idThree s₁) (C.idThree (C.idTwo (C.idOne a))))) :=
    heq_of_eq (C.interchangeThreeZeroOne
      (C.idThree (C.idTwo (C.idOne a))) Δ (C.idThree s₁)
      (C.idThree (C.idTwo (C.idOne a))))
  have hMcross : HEq
      (C.compThreeZero
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ)
        (C.compThreeOne (C.idThree s₁) (C.idThree (C.idTwo (C.idOne a)))))
      (C.compThreeOne
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ)
        (C.compThreeOne (C.idThree s₁) (C.idThree (C.idTwo (C.idOne a))))) :=
    hCrossGen _ _
  have hMQ1 : HEq (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ) Δ :=
    (castThree_heq _ _ _).symm.trans (heq_of_eq (C.threeOneIdLeft Δ))
  have hMQ2 : HEq
      (C.compThreeOne (C.idThree s₁) (C.idThree (C.idTwo (C.idOne a))))
      (C.idThree s₁) :=
    (castThree_heq _ _ _).symm.trans
      (heq_of_eq (C.threeOneIdRight (C.idThree s₁)))
  have hMcollapse : HEq
      (C.compThreeOne
        (C.compThreeOne (C.idThree (C.idTwo (C.idOne a))) Δ)
        (C.compThreeOne (C.idThree s₁) (C.idThree (C.idTwo (C.idOne a)))))
      (C.compThreeOne Δ (C.idThree s₁)) :=
    hCongOne
      (heq_of_eq (C.twoOneIdLeft s₂))
      (heq_of_eq (C.twoOneIdLeft t₂))
      (heq_of_eq (C.twoOneIdRight s₁))
      (heq_of_eq (C.twoOneIdRight s₁))
      hMQ1 hMQ2
  exact eq_of_heq
    (HEq.trans (HEq.trans (HEq.trans (HEq.trans hMstrip hMwrap) hMinter) hMcross)
      hMcollapse)

/-- Left whiskering commutes up to the braiding transports. -/
theorem identityEnd_whiskerLeft_comm
    (s₁ t₁ s₂ : C.Two (C.idOne a) (C.idOne a))
    (Γ : C.Three s₁ t₁) :
    C.castThree (C.eckmannHilton_comm s₁ s₂)
      (C.eckmannHilton_comm t₁ s₂)
      (C.compThreeOne Γ (C.idThree s₂)) =
      C.compThreeOne (C.idThree s₂) Γ := by
  have h := identityEnd_whiskerRight_comm C a s₂ s₁ t₁ Γ
  have hS : C.eckmannHilton_comm s₁ s₂ =
      (C.eckmannHilton_comm s₂ s₁).symm := rfl
  have hT : C.eckmannHilton_comm t₁ s₂ =
      (C.eckmannHilton_comm s₂ t₁).symm := rfl
  rw [hS, hT]
  have hcast : C.castThree (C.eckmannHilton_comm s₂ s₁).symm
      (C.eckmannHilton_comm s₂ t₁).symm
      (C.compThreeOne Γ (C.idThree s₂)) =
      C.compThreeOne (C.idThree s₂) Γ := by
    have h' : C.castThree (C.eckmannHilton_comm s₂ s₁)
        (C.eckmannHilton_comm s₂ t₁)
        (C.compThreeOne (C.idThree s₂) Γ) =
        C.compThreeOne Γ (C.idThree s₂) := h
    have hback : C.castThree (C.eckmannHilton_comm s₂ s₁).symm
        (C.eckmannHilton_comm s₂ t₁).symm
        (C.castThree (C.eckmannHilton_comm s₂ s₁)
          (C.eckmannHilton_comm s₂ t₁)
          (C.compThreeOne (C.idThree s₂) Γ)) =
        C.compThreeOne (C.idThree s₂) Γ := by
      rw [C.castThree_castThree]
      rfl
    rw [h'] at hback
    exact hback
  exact hcast

/-- Heterogeneous form of right-whisker commutativity, with the braiding
endpoint transports suppressed. -/
theorem identityEnd_whiskerRight_heq
    (s₁ s₂ t₂ : C.Two (C.idOne a) (C.idOne a))
    (Delta : C.Three s₂ t₂) :
    HEq (C.compThreeOne (C.idThree s₁) Delta)
      (C.compThreeOne Delta (C.idThree s₁)) := by
  let hS := C.eckmannHilton_comm s₁ s₂
  let hT := C.eckmannHilton_comm s₁ t₂
  have castThree_heq : ∀ {α α' β β' : C.Two (C.idOne a) (C.idOne a)}
      (hα : α = α') (hβ : β = β') (X : C.Three α β),
      HEq (C.castThree hα hβ X) X := by
    intro α α' β β' hα hβ X
    cases hα
    cases hβ
    exact HEq.rfl
  have hCast := castThree_heq hS hT
    (C.compThreeOne (C.idThree s₁) Delta)
  exact hCast.symm.trans (heq_of_eq
    (identityEnd_whiskerRight_comm C a s₁ s₂ t₂ Delta))

/-- Heterogeneous form of left-whisker commutativity, with the braiding
endpoint transports suppressed. -/
theorem identityEnd_whiskerLeft_heq
    (s₁ t₁ s₂ : C.Two (C.idOne a) (C.idOne a))
    (Gamma : C.Three s₁ t₁) :
    HEq (C.compThreeOne Gamma (C.idThree s₂))
      (C.compThreeOne (C.idThree s₂) Gamma) := by
  let hS := C.eckmannHilton_comm s₁ s₂
  let hT := C.eckmannHilton_comm t₁ s₂
  have castThree_heq : ∀ {α α' β β' : C.Two (C.idOne a) (C.idOne a)}
      (hα : α = α') (hβ : β = β') (X : C.Three α β),
      HEq (C.castThree hα hβ X) X := by
    intro α α' β β' hα hβ X
    cases hα
    cases hβ
    exact HEq.rfl
  have hCast := castThree_heq hS hT
    (C.compThreeOne Gamma (C.idThree s₂))
  exact hCast.symm.trans (heq_of_eq
    (identityEnd_whiskerLeft_comm C a s₁ t₁ s₂ Gamma))

/-- Braided category structure with Eckmann--Hilton braiding, on the canonical
carrier. This and `identityEndSymmetric` are the only new global instances;
category and monoidal structure are the canonical `EndMonoidal` instances. -/
instance identityEndBraided :
    BraidedCategory.{x} (identityEndCarrier C a) where
  braiding X Y := eqToIso (C.eckmannHilton_comm X Y)
  braiding_naturality_right X {Y Z} f := by
    have hS : C.compTwoOne X Y = C.compTwoOne Y X :=
      C.eckmannHilton_comm X Y
    have hT : C.compTwoOne X Z = C.compTwoOne Z X :=
      C.eckmannHilton_comm X Z
    change (C.compThreeOne (C.idThree X) f) ≫ eqToHom hT =
      eqToHom hS ≫ C.compThreeOne f (C.idThree X)
    have hcomm : C.castThree hS hT (C.compThreeOne (C.idThree X) f) =
        C.compThreeOne f (C.idThree X) :=
      identityEnd_whiskerRight_comm C a X Y Z f
    have lhs : (C.compThreeOne (C.idThree X) f) ≫ eqToHom hT =
        C.castThree rfl hT (C.compThreeOne (C.idThree X) f) :=
      identityEnd_comp_eqToHom_eq_castThree C a _ hT
    have rhs : eqToHom hS ≫ C.compThreeOne f (C.idThree X) =
        C.castThree hS.symm rfl (C.compThreeOne f (C.idThree X)) :=
      identityEnd_eqToHom_comp_eq_castThree C a hS _
    rw [lhs, rhs]
    have hcast : C.castThree hS.symm rfl
        (C.castThree hS hT (C.compThreeOne (C.idThree X) f)) =
        C.castThree rfl hT (C.compThreeOne (C.idThree X) f) := by
      rw [C.castThree_castThree]
    rw [hcomm] at hcast
    exact hcast.symm
  braiding_naturality_left {X Y} f Z := by
    have hS : C.compTwoOne X Z = C.compTwoOne Z X :=
      C.eckmannHilton_comm X Z
    have hT : C.compTwoOne Y Z = C.compTwoOne Z Y :=
      C.eckmannHilton_comm Y Z
    change (C.compThreeOne f (C.idThree Z)) ≫ eqToHom hT =
      eqToHom hS ≫ C.compThreeOne (C.idThree Z) f
    have hcomm : C.castThree hS hT (C.compThreeOne f (C.idThree Z)) =
        C.compThreeOne (C.idThree Z) f :=
      identityEnd_whiskerLeft_comm C a X Y Z f
    have lhs : (C.compThreeOne f (C.idThree Z)) ≫ eqToHom hT =
        C.castThree rfl hT (C.compThreeOne f (C.idThree Z)) :=
      identityEnd_comp_eqToHom_eq_castThree C a _ hT
    have rhs : eqToHom hS ≫ C.compThreeOne (C.idThree Z) f =
        C.castThree hS.symm rfl (C.compThreeOne (C.idThree Z) f) :=
      identityEnd_eqToHom_comp_eq_castThree C a hS _
    rw [lhs, rhs]
    have hcast : C.castThree hS.symm rfl
        (C.castThree hS hT (C.compThreeOne f (C.idThree Z))) =
        C.castThree rfl hT (C.compThreeOne f (C.idThree Z)) := by
      rw [C.castThree_castThree]
    rw [hcomm] at hcast
    exact hcast.symm
  hexagon_forward X Y Z := by
    have hA1 : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) := C.twoOneAssoc X Y Z
    have hC1 : X ⊗ (Y ⊗ Z) = (Y ⊗ Z) ⊗ X :=
      C.eckmannHilton_comm X (C.compTwoOne Y Z)
    have hA2 : (Y ⊗ Z) ⊗ X = Y ⊗ (Z ⊗ X) := C.twoOneAssoc Y Z X
    have hC2 : X ⊗ Y = Y ⊗ X := C.eckmannHilton_comm X Y
    have hA3 : (Y ⊗ X) ⊗ Z = Y ⊗ (X ⊗ Z) := C.twoOneAssoc Y X Z
    have hC3 : X ⊗ Z = Z ⊗ X := C.eckmannHilton_comm X Z
    change (eqToHom hA1 ≫ eqToHom hC1 ≫ eqToHom hA2 =
      (eqToHom hC2 ▷ Z) ≫ eqToHom hA3 ≫ (Y ◁ eqToHom hC3))
    simp only [identityEnd_whiskerRight_eqToHom, identityEnd_whiskerLeft_eqToHom,
      eqToHom_trans]
  hexagon_reverse X Y Z := by
    have hA1 : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) := C.twoOneAssoc X Y Z
    have hC1 : (X ⊗ Y) ⊗ Z = Z ⊗ (X ⊗ Y) :=
      C.eckmannHilton_comm (C.compTwoOne X Y) Z
    have hA2 : Z ⊗ (X ⊗ Y) = (Z ⊗ X) ⊗ Y := (C.twoOneAssoc Z X Y).symm
    have hC2 : Y ⊗ Z = Z ⊗ Y := C.eckmannHilton_comm Y Z
    have hA3 : X ⊗ (Z ⊗ Y) = (X ⊗ Z) ⊗ Y := (C.twoOneAssoc X Z Y).symm
    have hC3 : X ⊗ Z = Z ⊗ X := C.eckmannHilton_comm X Z
    change (eqToHom hA1.symm ≫ eqToHom hC1 ≫ eqToHom hA2 =
      (X ◁ eqToHom hC2) ≫ eqToHom hA3 ≫ (eqToHom hC3 ▷ Y))
    simp only [identityEnd_whiskerRight_eqToHom, identityEnd_whiskerLeft_eqToHom,
      eqToHom_trans]

/-- Tensor products of identity-end 3-cells commute heterogeneously.  The
suppressed endpoint transports are precisely the Eckmann--Hilton braidings. -/
theorem identityEnd_compThreeOne_comm_heq
    {s t u v : C.Two (C.idOne a) (C.idOne a)}
    (Gamma : C.Three s t) (Delta : C.Three u v) :
    HEq (C.compThreeOne Gamma Delta) (C.compThreeOne Delta Gamma) := by
  let hS := C.eckmannHilton_comm s u
  let hT := C.eckmannHilton_comm t v
  have hNat := @BraidedCategory.braiding_naturality
    (identityEndCarrier C a) _ _ _ s u t v Gamma Delta
  have hSquare : C.compThreeOne Gamma Delta ≫ eqToHom hT =
      eqToHom hS ≫ C.compThreeOne Delta Gamma := by
    rw [identityEnd_tensorHom_eq_compThreeOne C a,
      identityEnd_tensorHom_eq_compThreeOne C a] at hNat
    change C.compThreeOne Gamma Delta ≫ eqToHom hT =
      eqToHom hS ≫ C.compThreeOne Delta Gamma at hNat
    exact hNat
  have heq_of_square : ∀ {X X' Y Y' : identityEndCarrier C a}
      (f : X ⟶ Y) (g : X' ⟶ Y')
      (hX : X = X') (hY : Y = Y'),
      f ≫ eqToHom hY = eqToHom hX ≫ g → HEq f g := by
    intro X X' Y Y' f g hX hY h
    cases hX
    cases hY
    simpa only [eqToHom_refl, Category.comp_id,
      Category.id_comp] using heq_of_eq h
  exact heq_of_square (C.compThreeOne Gamma Delta)
    (C.compThreeOne Delta Gamma) hS hT hSquare

/-- Symmetric category structure via double-braiding identity, on the canonical
carrier. -/
instance identityEndSymmetric :
    SymmetricCategory.{x} (identityEndCarrier C a) where
  symmetry X Y := by
    have hC1 : X ⊗ Y = Y ⊗ X := C.eckmannHilton_comm X Y
    have hC2 : Y ⊗ X = X ⊗ Y := C.eckmannHilton_comm Y X
    change (eqToHom hC1 ≫ eqToHom hC2 = 𝟙 (X ⊗ Y))
    simp only [← eqToHom_refl, eqToHom_trans]

end StrictThreeCategory
end CategoryTheory
