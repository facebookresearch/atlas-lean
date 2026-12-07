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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Transport of pseudofunctor equivalences along definitional equality

When `E : P' ≌ Q` is transported along `hp : P = P'`, components are only
propositionally equal due to functor bicategory identifying pseudofunctors up to
defeq object maps. HEq is required.

Minimal transport API for duality consumers like `T^{coop}`: extraction of `hom`/`inv`
after transport and generic two-endpoint rebase for `Bicategory.Equivalence`
preserving chosen data. Statements kept at `HEq` level.

## Main definitions
* `Equivalence.rebase` — rebases `a₁ ≌ b₁` along `a₀=a₁`, `b₀=b₁` to `a₀≌b₀`
* `rebase_hom/inv/unit/counit` — HEq pinning
* `Pseudofunctor.transport_hom_app`, `transport_inv_app`, `transport₁_*` — two-
  and one-endpoint extraction of `hom`/`inv` and naturality HEq
* `rebase_hom_app`, `rebase_inv_app`, `rebase_unit/counit_app` — rebase analogues
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

open scoped Pseudofunctor.StrongTrans

namespace Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

namespace Equivalence

/-- Rebase a bicategorical equivalence along equalities of its endpoints.

Given `ha : a₀ = a₁` and `hb : b₀ = b₁` and `e : a₁ ≌ b₁`, produce
`a₀ ≌ b₀` by substitution. The resulting equivalence preserves the chosen
`hom`, `inv`, `unit`, and `counit` up to heterogeneous equality, rather than
forming a new adjointification. This is the generic two-endpoint analogue of
`eqToHom` transport for `Bicategory.Equivalence`. -/
def rebase {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : a₁ ≌ b₁) : a₀ ≌ b₀ := by
  subst ha
  subst hb
  exact e

theorem rebase_hom {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : a₁ ≌ b₁) : HEq (rebase ha hb e).hom e.hom := by
  subst ha
  subst hb
  rfl

theorem rebase_inv {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : a₁ ≌ b₁) : HEq (rebase ha hb e).inv e.inv := by
  subst ha
  subst hb
  rfl

theorem rebase_unit {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : a₁ ≌ b₁) : HEq (rebase ha hb e).unit e.unit := by
  subst ha
  subst hb
  rfl

theorem rebase_counit {a₀ a₁ b₀ b₁ : C} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (e : a₁ ≌ b₁) : HEq (rebase ha hb e).counit e.counit := by
  subst ha
  subst hb
  rfl

end Equivalence

end Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

namespace Pseudofunctor

/-- Transport of an equivalence along an equality of its source pseudofunctor,
specialized to the hom component.

Given `hp : P = P'` and `E : Bicategory.Equivalence P' Q`, and a morphism
`u : P.obj x ⟶ Q.obj x` heterogeneous-equal to `E.hom.app x`, the transported
equivalence has `hom.app x = u`. -/
theorem transport₁_hom_app {P P' Q : A ⥤ᵖ D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) (x : A) (u : P.obj x ⟶ Q.obj x)
    (hu : HEq u (E.hom.app x)) :
    (hp ▸ E : Bicategory.Equivalence P Q).hom.app x = u := by
  subst hp
  exact (eq_of_heq hu).symm

/-- Transport of an equivalence along an equality of its source pseudofunctor,
specialized to the inverse component.

Given `hp : P = P'` and `E : Bicategory.Equivalence P' Q`, and a morphism
`u : Q.obj x ⟶ P.obj x` heterogeneous-equal to `E.inv.app x`, the transported
equivalence has `inv.app x = u`. -/
theorem transport₁_inv_app {P P' Q : A ⥤ᵖ D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) (x : A) (u : Q.obj x ⟶ P.obj x)
    (hu : HEq u (E.inv.app x)) :
    (hp ▸ E : Bicategory.Equivalence P Q).inv.app x = u := by
  subst hp
  exact (eq_of_heq hu).symm

/-- Transport of an equivalence along equalities of both endpoints,
specialized to the hom component.

Given `hp : P = P'` and `hq : Q = Q'` and `E : Bicategory.Equivalence P' Q'`,
and a morphism `u : P.obj x ⟶ Q.obj x` heterogeneous-equal to `E.hom.app x`,
the transported equivalence has `hom.app x = u`. -/
theorem transport_hom_app {P P' Q Q' : A ⥤ᵖ D} (hp : P = P') (hq : Q = Q')
    (E : Bicategory.Equivalence P' Q') (x : A) (u : P.obj x ⟶ Q.obj x)
    (hu : HEq u (E.hom.app x)) :
    (hp ▸ hq ▸ E : Bicategory.Equivalence P Q).hom.app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

/-- Transport of an equivalence along equalities of both endpoints,
specialized to the inverse component. -/
theorem transport_inv_app {P P' Q Q' : A ⥤ᵖ D} (hp : P = P') (hq : Q = Q')
    (E : Bicategory.Equivalence P' Q') (x : A) (u : Q.obj x ⟶ P.obj x)
    (hu : HEq u (E.inv.app x)) :
    (hp ▸ hq ▸ E : Bicategory.Equivalence P Q).inv.app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

/-- Transport of an equivalence along equalities of both endpoints,
specialized to the hom naturality square.

The type of the transported naturality mentions transported `app`s, hence
heterogeneous equality is required. -/
theorem transport_hom_naturality {P P' Q Q' : A ⥤ᵖ D} (hp : P = P') (hq : Q = Q')
    (E : Bicategory.Equivalence P' Q') {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ hq ▸ E : Bicategory.Equivalence P Q).hom.naturality f)
      (E.hom.naturality f) := by
  subst hp
  subst hq
  rfl

/-- Transport of an equivalence along equalities of both endpoints,
specialized to the inverse naturality square. -/
theorem transport_inv_naturality {P P' Q Q' : A ⥤ᵖ D} (hp : P = P') (hq : Q = Q')
    (E : Bicategory.Equivalence P' Q') {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ hq ▸ E : Bicategory.Equivalence P Q).inv.naturality f)
      (E.inv.naturality f) := by
  subst hp
  subst hq
  rfl

/-- Transport of an equivalence along an equality of its source,
specialized to the hom naturality square. -/
theorem transport₁_hom_naturality {P P' Q : A ⥤ᵖ D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ E : Bicategory.Equivalence P Q).hom.naturality f)
      (E.hom.naturality f) := by
  subst hp
  rfl

/-- Transport of an equivalence along an equality of its source,
specialized to the inverse naturality square. -/
theorem transport₁_inv_naturality {P P' Q : A ⥤ᵖ D} (hp : P = P')
    (E : Bicategory.Equivalence P' Q) {x y : A} (f : x ⟶ y) :
    HEq ((hp ▸ E : Bicategory.Equivalence P Q).inv.naturality f)
      (E.inv.naturality f) := by
  subst hp
  rfl

/-- Rebase of an equivalence along equalities of both endpoints,
specialized to the hom component at an object.

Given `hp : P₀ = P₁`, `hq : Q₀ = Q₁` and `E : Bicategory.Equivalence P₁ Q₁`,
and a morphism `u : P₀.obj x ⟶ Q₀.obj x` heterogeneous-equal to
`E.hom.app x`, the rebased equivalence has `hom.app x = u`. -/
theorem rebase_hom_app {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) (x : A) (u : P₀.obj x ⟶ Q₀.obj x)
    (hu : HEq u (E.hom.app x)) :
    (Bicategory.Equivalence.rebase hp hq E).hom.app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

/-- Rebase of an equivalence along equalities of both endpoints,
specialized to the hom naturality square.

Given `hp : P₀ = P₁`, `hq : Q₀ = Q₁` and `E : Bicategory.Equivalence P₁ Q₁`,
and a morphism `f : x ⟶ y`, the rebased equivalence has hom naturality
heterogeneous-equal to that of `E`. -/
theorem rebase_hom_naturality {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) {x y : A} (f : x ⟶ y) :
    HEq ((Bicategory.Equivalence.rebase hp hq E).hom.naturality f)
      (E.hom.naturality f) := by
  subst hp
  subst hq
  rfl

/-- Rebase of an equivalence along equalities of both endpoints,
specialized to the inverse component at an object. -/
theorem rebase_inv_app {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) (x : A) (u : Q₀.obj x ⟶ P₀.obj x)
    (hu : HEq u (E.inv.app x)) :
    (Bicategory.Equivalence.rebase hp hq E).inv.app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

/-- Rebase of an equivalence along equalities of both endpoints,
specialized to the unit component at an object.

The unit is an isomorphism of strong transformations; we pin its forward
component at `x`. -/
theorem rebase_unit_app {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) (x : A)
    (u : 𝟙 (P₀.obj x) ⟶ (Bicategory.Equivalence.rebase hp hq E).hom.app x ≫
        (Bicategory.Equivalence.rebase hp hq E).inv.app x)
    (hu : HEq u ((E.unit.hom.as).app x)) :
    ((Bicategory.Equivalence.rebase hp hq E).unit.hom.as).app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

/-- Rebase of an equivalence along equalities of both endpoints,
specialized to the counit component at an object. -/
theorem rebase_counit_app {P₀ P₁ Q₀ Q₁ : A ⥤ᵖ D} (hp : P₀ = P₁) (hq : Q₀ = Q₁)
    (E : Bicategory.Equivalence P₁ Q₁) (x : A)
    (u : (Bicategory.Equivalence.rebase hp hq E).inv.app x ≫
        (Bicategory.Equivalence.rebase hp hq E).hom.app x ⟶ 𝟙 (Q₀.obj x))
    (hu : HEq u ((E.counit.hom.as).app x)) :
    ((Bicategory.Equivalence.rebase hp hq E).counit.hom.as).app x = u := by
  subst hp
  subst hq
  exact (eq_of_heq hu).symm

end Pseudofunctor

end CategoryTheory
