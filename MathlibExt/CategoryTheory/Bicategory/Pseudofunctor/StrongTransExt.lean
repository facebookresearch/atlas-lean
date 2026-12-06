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

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Extensionality for strong transformations of pseudofunctors

This file provides the narrow home for primitive whole-field extensionality
`st_ext` and `st_hext`, plus the higher-level extensionality utilities that
build on them. `Mathlib` already gives `Modification` an `@[ext]` lemma and
`Hom` a pointwise `homCategory.ext`, but gives `StrongTrans` none, and offers
no other route to an equality of strong transformations.

The type of `naturality` mentions `app`, so the two hypotheses cannot be independent:
`app` must come as a plain equality and `naturality` as an `HEq`. This is also why
`ext'` cannot be tagged `@[ext]` — the `ext` attribute does not discharge an `HEq`.

`st_ext` and `st_hext` are the primitive forms: they take the whole `naturality`
field as an `HEq`. `ext'` is a corollary converting pointwise naturality `HEq`
into whole-field `HEq` after `app` equality; `ext` is a further corollary using
pointwise `app` equality.

## Main definitions

* `Pseudofunctor.StrongTrans.st_ext`: primitive whole-field extensionality.
* `Pseudofunctor.StrongTrans.st_hext`: heterogeneous version allowing equal but
  not definitionally equal source and target pseudofunctors.
* `Pseudofunctor.StrongTrans.ext'`: extensionality with pointwise naturality `HEq`,
  derived from `st_ext`.
* `Pseudofunctor.StrongTrans.ext`: convenience pointwise version using
  `∀ a, η.app a = θ.app a`, derived from `ext'`.
* `Pseudofunctor.StrongTrans.eqToHom_as_app`: component of an `eqToHom` between
  strong transformations, with unapplied `app` equality.
* `Pseudofunctor.StrongTrans.eqToHom_as_app'`: pointwise form, usable when the
  equality is already applied at an object.
* `Pseudofunctor.StrongTrans.eqToIso_hom_as_app'`: component of the `hom` part
  of an `eqToIso` between strong transformations.
* `Pseudofunctor.StrongTrans.eqToIso_inv_as_app'`: component of the `inv` part
  of an `eqToIso` between strong transformations.
* `Pseudofunctor.StrongTrans.isoOfEq`: packaged `eqToIso` constructor for
  strong transformations, avoiding a bare `eqToIso` in ambiguous hom-category
  contexts.
* `Pseudofunctor.StrongTrans.isoOfEq_hom_as_app'`: component of `(isoOfEq p).hom`.
* `Pseudofunctor.StrongTrans.isoOfEq_inv_as_app'`: component of `(isoOfEq p).inv`.
* `Pseudofunctor.StrongTrans.Hom.hext`: heterogeneous extensionality for
  modifications, discharging `eqToHom` conjugations via `conj_eqToHom_iff_heq`.
* `Pseudofunctor.StrongTrans.Hom.isoOfEq_conj_iff_heq`: `isoOfEq`-conjugated
  equality is equivalent to `HEq`, wrapping `conj_eqToHom_iff_heq` with the
  canonical hom-category instance.
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Pseudofunctor.StrongTrans

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C}

/-- Primitive whole-field extensionality for strong transformations.

`Mathlib` has `Modification.ext` and `homCategory.ext` but no analogue for
`StrongTrans`. The naturality field's type mentions `app`, so the
hypothesis must be heterogeneous with explicit binders to elaborate.

This is the primitive form: `ext'` is a corollary converting pointwise naturality
`HEq` into whole-field `HEq` after `app` equality. -/
lemma st_ext {η θ : StrongTrans F G}
    (ha : η.app = θ.app)
    (hn : HEq (@StrongTrans.naturality _ _ _ _ _ _ η)
        (@StrongTrans.naturality _ _ _ _ _ _ θ)) :
    η = θ := by
  cases η
  cases θ
  cases ha
  cases hn
  rfl

/-- Heterogeneous extensionality for strong transformations between
pseudofunctors that are propositionally equal.

Used for reassociation lemmas where the source and target pseudofunctors differ
only by `Pseudofunctor.comp_assoc`. -/
lemma st_hext {F₁ G₁ F₂ G₂ : Pseudofunctor B C}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η : StrongTrans F₁ G₁} {θ : StrongTrans F₂ G₂}
    (ha : HEq η.app θ.app)
    (hn : HEq (@StrongTrans.naturality _ _ _ _ _ _ η)
        (@StrongTrans.naturality _ _ _ _ _ _ θ)) :
    HEq η θ := by
  subst hF
  subst hG
  exact heq_of_eq (st_ext (eq_of_heq ha) hn)

/--
Extensionality for strong transformations, derived from `st_ext`.

`Mathlib` has no ext lemma for `StrongTrans`: `Modification` carries `@[ext]`,
`StrongTrans` does not, and there is no other route to an equality of strong
transformations.

`naturality`'s type mentions `app`, so the two hypotheses cannot be independent;
`app` is a plain equality and `naturality` is an `HEq`. This converts pointwise
naturality `HEq` into whole `naturality` equality after `app` equality.
-/
theorem ext' {η θ : StrongTrans F G} (happ : η.app = θ.app)
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f) (θ.naturality f)) : η = θ := by
  apply st_ext happ
  obtain ⟨app₁, nat₁, _, _, _⟩ := η
  obtain ⟨app₂, nat₂, _, _, _⟩ := θ
  dsimp at happ
  subst happ
  apply heq_of_eq
  funext a b f
  exact eq_of_heq (hnat f)

/--
Convenience extensionality using pointwise equality of `app`, derived from `ext'`.

Derives `η.app = θ.app` via `funext` from `happ : ∀ a, η.app a = θ.app a`.
-/
theorem ext {η θ : StrongTrans F G} (happ : ∀ a : B, η.app a = θ.app a)
    (hnat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f) (θ.naturality f)) : η = θ :=
  ext' (funext happ) hnat

/-- The component of an `eqToHom` between strong transformations.

Anyone who uses `ext'` will want this the moment a transport appears: an equality
of strong transformations that is not `rfl` forces an `eqToIso` into the surrounding
construction, and this is what takes its component apart again. -/
theorem eqToHom_as_app {η θ : F ⟶ G} (p : η = θ) (hp : η.app = θ.app) (a : B) :
    (eqToHom p : η ⟶ θ).as.app a = eqToHom (congrFun hp a) := by
  cases p
  simp

/--
Pointwise form of `eqToHom_as_app`, and the one that is actually usable.

Three things, each of which cost real time:

* the hypothesis must be **applied at `a`**. With the unapplied `hp : η.app = θ.app`
  the conclusion is `eqToHom (congrFun hp a)`, and nothing downstream can act on it —
  `eqToHom_refl` needs syntactically equal endpoints, which these are not. Applied,
  and with `hp := rfl` at the call site, the conclusion is definitionally
  `CategoryStruct.id _`;
* `p` must be passed explicitly. Left as `_`, the elaborator does not solve it from the
  expected type and reports a bare metavariable;
* at the call site, write the right-hand side as `CategoryStruct.id X`, not `𝟙 X`. The
  notation elaborates the `Category` instance by a different route and the ascription then
  fails to typecheck at all.
-/
theorem eqToHom_as_app' {η θ : F ⟶ G} (p : η = θ) (a : B) (hp : η.app a = θ.app a) :
    (eqToHom p : η ⟶ θ).as.app a = eqToHom hp := by
  cases p
  rw [show hp = rfl from rfl]
  simp

/-- Component of the `hom` part of an `eqToIso` between strong transformations.

This is the `Iso` analogue of `eqToHom_as_app'`: it extracts the component
of `(eqToIso p).hom`. Since `(eqToIso p).hom = eqToHom p` definitionally,
it follows directly from `eqToHom_as_app'`. -/
theorem eqToIso_hom_as_app' {η θ : F ⟶ G} (p : η = θ) (a : B)
    (hp : η.app a = θ.app a) :
    (eqToIso p).hom.as.app a = eqToHom hp :=
  eqToHom_as_app' p a hp

/-- Component of the `inv` part of an `eqToIso` between strong transformations.

Since `(eqToIso p).inv = eqToHom p.symm` definitionally, this follows from
`eqToHom_as_app'` applied to `p.symm`. -/
theorem eqToIso_inv_as_app' {η θ : F ⟶ G} (p : η = θ) (a : B)
    (hp : θ.app a = η.app a) :
    (eqToIso p).inv.as.app a = eqToHom hp :=
  eqToHom_as_app' p.symm a hp

/-- Packaged equality-to-isomorphism constructor for strong transformations.

This is `eqToIso p` typed in the already well-typed `StrongTrans` namespace,
so `opHom` clients can write `StrongTrans.isoOfEq p` and these component
lemmas instead of elaborating bare `eqToIso` in an ambiguous hom-category
instance context. -/
def isoOfEq {η θ : F ⟶ G} (p : η = θ) : η ≅ θ :=
  eqToIso p

/-- Component of `(isoOfEq p).hom`, derived from `eqToIso_hom_as_app'`. -/
theorem isoOfEq_hom_as_app' {η θ : F ⟶ G} (p : η = θ) (a : B)
    (hp : η.app a = θ.app a) :
    (isoOfEq p).hom.as.app a = eqToHom hp :=
  eqToIso_hom_as_app' p a hp

/-- Component of `(isoOfEq p).inv`, derived from `eqToIso_inv_as_app'`. -/
theorem isoOfEq_inv_as_app' {η θ : F ⟶ G} (p : η = θ) (a : B)
    (hp : θ.app a = η.app a) :
    (isoOfEq p).inv.as.app a = eqToHom hp :=
  eqToIso_inv_as_app' p a hp

/-- Heterogeneous extensionality for modifications between strong transformations.

Equality-transport conjugations arising from `eqToHom` can be discharged through
`CategoryTheory.conj_eqToHom_iff_heq`, reducing to pointwise `HEq` of the
underlying 2-cell components. This lemma packages the remaining step using the
existing `homCategory.ext`. -/
theorem Hom.hext {η θ η' θ' : StrongTrans F G}
    (hη : η = η') (hθ : θ = θ')
    {Γ : Hom η θ} {Δ : Hom η' θ'}
    (happ : ∀ a : B, HEq (Γ.as.app a) (Δ.as.app a)) :
    HEq Γ Δ := by
  subst hη
  subst hθ
  apply heq_of_eq
  apply homCategory.ext
  intro a
  exact eq_of_heq (happ a)

/-- `isoOfEq`-conjugated equality of modifications is equivalent to `HEq`.

This packages `CategoryTheory.conj_eqToHom_iff_heq` with the canonical
`Pseudofunctor.StrongTrans.homCategory` instance and the `isoOfEq = eqToIso`
definitional identification, so callers need no instance manipulation. -/
theorem Hom.isoOfEq_conj_iff_heq
    {η θ η' θ' : StrongTrans F G}
    (Γ : Hom η θ) (Δ : Hom η' θ')
    (p : η = η') (q : θ = θ') :
    Γ = CategoryStruct.comp (isoOfEq p).hom
      (CategoryStruct.comp Δ (isoOfEq q).inv) ↔ HEq Γ Δ := by
  let : Category (F ⟶ G) := homCategory
  have h_eq : CategoryStruct.comp (isoOfEq p).hom
      (CategoryStruct.comp Δ (isoOfEq q).inv)
      = eqToHom p ≫ Δ ≫ eqToHom q.symm := rfl
  rw [h_eq]
  exact conj_eqToHom_iff_heq Γ Δ p q

end Pseudofunctor.StrongTrans

end CategoryTheory
