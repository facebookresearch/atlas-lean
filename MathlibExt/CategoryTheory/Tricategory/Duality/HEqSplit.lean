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

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Tactic.CategoryTheory.BicategoricalComp
public import MathlibExt.CategoryTheory.Bicategory.HEq
public import MathlibExt.CategoryTheory.Iso
public import MathlibExt.CategoryTheory.Iso.CategoryTransport

/-!
# Heterogeneous equality splitters for duality transport

Heterogeneous equality splitters for duality transport.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped CategoryTheory.Bicategory

/-! ## Iso projection adapters

They move an `HEq` between the projections of two isomorphisms and an `HEq` between
the isomorphisms themselves, allowing bridges stated at `iso`, `hom`, or `inv` level
to match the form produced by normalization.
-/


/-- Inverses determine homs: from `I.inv = J.inv`, `I.hom = J.hom`.

Written out rather than via `Iso.inv_eq_inv`, which introduces `Classical.choice`. -/
theorem hom_eq_hom_of_inv_eq_inv {C : Type*} [Category C] {X Y : C} {I J : X ≅ Y}
    (h : I.inv = J.inv) : I.hom = J.hom := by
  calc I.hom = I.hom ≫ J.inv ≫ J.hom := by rw [J.inv_hom_id, Category.comp_id]
    _ = I.hom ≫ I.inv ≫ J.hom := by rw [h]
    _ = J.hom := by rw [← Category.assoc, I.hom_inv_id, Category.id_comp]

/-- From an `HEq` of the `inv`s over equal endpoints, an `HEq` of the `hom`s.
This is the adapter reached for when a bridge is stated at `inv` and the pasting
wants a `hom`. -/
theorem heq_iso_hom_of_inv {C : Type*} [Category C] {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    {I : X ≅ Y} {J : X' ≅ Y'} (h : HEq I.inv J.inv) : HEq I.hom J.hom := by
  subst hX; subst hY; rw [hom_eq_hom_of_inv_eq_inv (eq_of_heq h)]

/-- Transport inversion of isomorphisms along equal endpoints and an `HEq`. -/
theorem heq_iso_symm {C : Type*} [Category C]
    {X Y X' Y' : C} (hX : X = X') (hY : Y = Y')
    {I : X ≅ Y} {J : X' ≅ Y'} (h : HEq I J) :
    HEq I.symm J.symm := by
  subst hX; subst hY; rw [eq_of_heq h]

/-- Transport composition of isomorphisms along equal endpoints and factorwise `HEq`s. -/
theorem heq_iso_trans {C : Type*} [Category C]
    {X Y Z X' Y' Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {I : X ≅ Y} {J : Y ≅ Z} {K : X' ≅ Y'} {L : Y' ≅ Z'}
    (h1 : HEq I K) (h2 : HEq J L) : HEq (I ≪≫ J) (K ≪≫ L) := by
  subst hX; subst hY; subst hZ; rw [eq_of_heq h1, eq_of_heq h2]

namespace Bicategory

/-! ## Whiskered pasting splitters

`heq_comp` in Mathlib handles a bare `≫`. These two handle the two shapes a
normal form actually produces, in which one factor is whiskered: the whiskering's
1-cell argument is an index, so it cannot be `subst`ed out by `heq_comp` and needs
its own equality hypothesis.
-/

/-- Transport of a pasting `α ◁ c ≫ u`. -/
theorem heq_whiskerLeft_comp {H : Type*} [Bicategory H] {X Y Z : H}
    {α α' : X ⟶ Y} (hα : α = α') {M M' : Y ⟶ Z} (hM : M = M') {N N' : Y ⟶ Z} (hN : N = N')
    {W W' : X ⟶ Z} (hW : W = W')
    {c : M ⟶ N} {c' : M' ⟶ N'} (hc : HEq c c')
    {u : α ≫ N ⟶ W} {u' : α' ≫ N' ⟶ W'} (hu : HEq u u') :
    HEq (α ◁ c ≫ u) (α' ◁ c' ≫ u') := by
  subst hα; subst hM; subst hN; subst hW; rw [eq_of_heq hc, eq_of_heq hu]

/-- Transport of a pasting `u ≫ c ▷ α` along equalities of its 1-cells. -/
theorem heq_comp_whiskerRight {H : Type*} [Bicategory H] {X Y Z : H}
    {M M' : X ⟶ Y} (hM : M = M') {N N' : X ⟶ Y} (hN : N = N')
    {α α' : Y ⟶ Z} (hα : α = α') {W W' : X ⟶ Z} (hW : W = W')
    {u : W ⟶ M ≫ α} {u' : W' ⟶ M' ≫ α'} (hu : HEq u u')
    {c : M ⟶ N} {c' : M' ⟶ N'} (hc : HEq c c') :
    HEq (u ≫ c ▷ α) (u' ≫ c' ▷ α') := by
  subst hM; subst hN; subst hα; subst hW; rw [eq_of_heq hu, eq_of_heq hc]

/-! ## Bicategorical composition congruence

Genuine `⊗≫` (`bicategoricalComp`), not bare 1-cell `≫` (`heq_bicat_comp`).
-/

/-- Transport of a `⊗≫`-pasting along equalities of its 1-cell endpoints.

This is genuine bicategorical composition (`bicategoricalComp`, `η ⊗≫ θ`),
not bare bicategorical 1-cell composition (`heq_bicat_comp`'s `f ≫ g`):
`η ⊗≫ θ` unfolds definitionally to `η ≫ ⊗𝟙.hom ≫ θ`, so two `heq_comp`
applications in the hom-category close it once the outer factors (`hη`, `hθ`)
and the middle tensorator hom (`hmid`) are supplied as `HEq`s.

The middle premise `hmid` is stated with `bicategoricalIso` so the exact
coherence iso on each side is visible; it is not hidden, weakened, or
inferred. The coherence instances `inst`/`inst'` stay instance-implicit
(house style), but consumers over elaborate endpoint pairs should pass them
explicitly via ascribed `inferInstance` over the concrete pair: without this
Lean synthesizes the instance-implicit middles before the 1-cell metas unify
and can fail even when the identical pair synthesizes in isolation. No
`Eq.mpr` appears in the public statement. -/
theorem heq_bicategoricalComp {H : Type*} [Bicategory H] {A B : H}
    {f f' g g' h h' i i' : A ⟶ B}
    [inst : BicategoricalCoherence g h]
    [inst' : BicategoricalCoherence g' h']
    (hf : f = f') (hg : g = g') (hh : h = h') (hi : i = i')
    {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η')
    (hmid : HEq (bicategoricalIso g h).hom (bicategoricalIso g' h').hom)
    {θ : h ⟶ i} {θ' : h' ⟶ i'} (hθ : HEq θ θ') :
    HEq (η ⊗≫ θ) (η' ⊗≫ θ') := by
  change HEq (η ≫ (bicategoricalIso g h).hom ≫ θ)
    (η' ≫ (bicategoricalIso g' h').hom ≫ θ')
  exact heq_comp hf hg hi hη (heq_comp hg hh hi hmid hθ)

/-! ## Associator congruence

Endpoint-aware congruence for the bicategorical associator, mirroring
`heq_comp`: four object equalities plus three 1-cell `HEq`s transport the
associator `Iso`. Stated at `Iso` level; reach the `hom` level with the
existing `heq_iso_hom` adapter, so no `hom`-level twin is needed.
-/

/-- Transport of an associator `α_ f g h` along object equalities and
1-cell `HEq`s. -/
theorem heq_associator_iso {H : Type*} [Bicategory H]
    {a a' b b' c c' d d' : H}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f')
    {g : b ⟶ c} {g' : b' ⟶ c'} (hg : HEq g g')
    {h : c ⟶ d} {h' : c' ⟶ d'} (hh : HEq h h') :
    HEq (α_ f g h) (α_ f' g' h') := by
  subst ha; subst hb; subst hc; subst hd
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hh]

end Bicategory

namespace BicategoricalCoherence

/-! ## `BicategoricalCoherence` constructor congruence

Whole-record `HEq` congruence for the five `BicategoricalCoherence`
constructors the duality bridges touch (`refl`, `whiskerLeft`,
`whiskerRight`, `assoc`, `assoc'`), plus the record-to-`iso` adapter that
feeds `heq_iso_hom`. Each takes banked `Eq` legs for the 1-cell indices and
one whole-record `HEq` premise; the `Eq` legs are eliminated by `subst`
inside, so no mixed staged/composite motive is ever formed.
-/

universe w v u

/-- Coherence-`assoc` congruence at the whole-record level under `Eq` legs
and a whole-record `HEq` premise. -/
theorem heq_assoc_of {B : Type u} [Bicategory.{w, v} B]
    {a b c d : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : c ⟶ d} (hh : h = h')
    {i i' : a ⟶ d} (hi : i = i')
    {prem : BicategoricalCoherence (f ≫ g ≫ h) i}
    {prem' : BicategoricalCoherence (f' ≫ g' ≫ h') i'}
    (hprem : HEq prem prem') :
    HEq (BicategoricalCoherence.assoc f g h i)
      (BicategoricalCoherence.assoc f' g' h' i') := by
  subst hf; subst hg; subst hh; subst hi
  rw [eq_of_heq hprem]

/-- Coherence-`assoc'` congruence at the whole-record level (same shape). -/
theorem heq_assoc'_of {B : Type u} [Bicategory.{w, v} B]
    {a b c d : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : c ⟶ d} (hh : h = h')
    {i i' : a ⟶ d} (hi : i = i')
    {prem : BicategoricalCoherence i (f ≫ g ≫ h)}
    {prem' : BicategoricalCoherence i' (f' ≫ g' ≫ h')}
    (hprem : HEq prem prem') :
    HEq (BicategoricalCoherence.assoc' f g h i)
      (BicategoricalCoherence.assoc' f' g' h' i') := by
  subst hf; subst hg; subst hh; subst hi
  rw [eq_of_heq hprem]

/-- Coherence-`whiskerLeft` congruence at the whole-record level. -/
theorem heq_whiskerLeft_of {B : Type u} [Bicategory.{w, v} B]
    {a b c : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : b ⟶ c} (hg : g = g')
    {h h' : b ⟶ c} (hh : h = h')
    {prem : BicategoricalCoherence g h}
    {prem' : BicategoricalCoherence g' h'}
    (hprem : HEq prem prem') :
    HEq (BicategoricalCoherence.whiskerLeft f g h)
      (BicategoricalCoherence.whiskerLeft f' g' h') := by
  subst hf; subst hg; subst hh
  rw [eq_of_heq hprem]

/-- Coherence-`whiskerRight` congruence at the whole-record level. -/
theorem heq_whiskerRight_of {B : Type u} [Bicategory.{w, v} B]
    {a b c : B}
    {f f' : a ⟶ b} (hf : f = f')
    {g g' : a ⟶ b} (hg : g = g')
    {h h' : b ⟶ c} (hh : h = h')
    {prem : BicategoricalCoherence f g}
    {prem' : BicategoricalCoherence f' g'}
    (hprem : HEq prem prem') :
    HEq (BicategoricalCoherence.whiskerRight f g h)
      (BicategoricalCoherence.whiskerRight f' g' h') := by
  subst hf; subst hg; subst hh
  rw [eq_of_heq hprem]

/-- Coherence-`refl` congruence at the whole-record level. -/
theorem heq_refl_of {B : Type u} [Bicategory.{w, v} B]
    {a b : B} {f f' : a ⟶ b} (hf : f = f') :
    HEq (BicategoricalCoherence.refl f)
      (BicategoricalCoherence.refl f') := by
  subst hf; rfl

/-- Whole-record `HEq` to `iso` `HEq` over equal endpoints. Feeds the
existing `heq_iso_hom` adapter to reach the `hom` level. -/
theorem heq_iso_of {B : Type u} [Bicategory.{w, v} B]
    {a b : B} {X X' : a ⟶ b} (hX : X = X')
    {Y Y' : a ⟶ b} (hY : Y = Y')
    {I : BicategoricalCoherence X Y} {J : BicategoricalCoherence X' Y'}
    (h : HEq I J) : HEq I.iso J.iso := by
  subst hX; subst hY
  rw [eq_of_heq h]

end BicategoricalCoherence

end CategoryTheory
