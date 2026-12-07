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

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.EqToHom

/-!
# Doubly degenerate tricategories — dimension-shifted foundation

Eugenia Cheng and Nick Gurski, *The periodic table of n-categories for low
dimensions II: degenerate tricategories*, Cahiers de Topologie et Géométrie
Différentielle Catégoriques 52(2) (2011), 82--125, arXiv:0706.2307,
Numdam `CTGDC_2011__52_2_82_0`. Section 2.3, Corollary 2.9 (a
doubly-degenerate tricategory gives a braided monoidal category),
Proposition 2.10 (a multiplicative functor is braided), Theorem 2.11 and
Corollary 2.12 (tricategory functors give multiplicative/braided functors),
Proposition 2.14, and Theorems 2.15--2.16 (arXiv:0706.2307 numbering) develop
the correspondence and its functoriality. This file provides only the monoidal
foundation supporting Corollary 2.9.

This module proves the honest dimension-shifted foundation: a tricategory with
one object `pt` and one 1-cell `line` up to explicit transports, with
`Subsingleton` only for objects and 1-cells (never for 2-cell or 3-cell
carriers). The monoidal category of 2-endomorphisms of `line` is the canonical
`CategoryTheory.EndMonoidal DD.line` from pinned Mathlib
`Mathlib/CategoryTheory/Bicategory/End.lean` applied to the single
hom-bicategory `T(pt, pt)`, reused rather than rebuilt to avoid a
non-definitional instance diamond. All 1-cell uniqueness is via explicit
`eqToHom` transports. This file does not define the extracted braiding; it
exposes the stable API (`pt`, `pt_unique`, `line`, `line_unique`, 1-cell
equalities, internal-biequivalence data, and the `End2` carrier with its
canonical monoidal instance) required by the dependent `Braided.lean` layer
and by triequivalence transport. It does not copy the bicategory-level
`Bicategory.DoublyDegenerate` without shifting dimensions: the tensor
composes 2-cells as 1-cells of the hom-bicategory via the canonical instance.

## Main definitions

* `DoublyDegenerate` — one object `pt` and one 1-cell `line` up to transports.
* `instSubsingleton_obj`, `instSubsingleton_hom` — uniqueness for objects/1-cells.
* `id_eq_line`, `line_comp_line`, `line_eq_id_comp` — 1-cell equalities.
* `isInternalBiequivalence`, `isInternallyBiequivalent` — every 1-cell is a
  biequivalence (for triequivalence transport).
* `End2` — the canonical `EndMonoidal DD.line` carrier `DD.line ⟶ DD.line`;
  its monoidal instance is the pinned Mathlib instance, not a custom rebuild.

## Nonclaims

No braiding is defined here; the braided extraction is a separate dependent
layer. No `Subsingleton` is asserted for 2-cells or 3-cells. No custom
monoidal structure is built here.
-/

@[expose] public section

namespace CategoryTheory
namespace Tricategory

open TricategoryStruct

universe x w v u

/-- A tricategory with one object `pt` and one 1-cell `line` up to explicit
transports. This is the dimension-shifted analogue of
`Bicategory.DoublyDegenerate`: equalities and subsingletons are only for
objects and 1-cells, never for 2-cell or 3-cell carriers. -/
class DoublyDegenerate (B : Type u) [Tricategory.{x, w, v, u} B] where
  /-- The unique object. -/
  pt : B
  /-- Every object equals `pt`. -/
  pt_unique : ∀ X : B, X = pt
  /-- The distinguished 1-cell `pt ⟶ pt`. -/
  line : pt ⟶ pt
  /-- Every 1-cell equals transported `line`. -/
  line_unique : ∀ {X Y : B} (f : X ⟶ Y),
    f = eqToHom (pt_unique X) ≫ line ≫ eqToHom (pt_unique Y).symm

namespace DoublyDegenerate

variable {B : Type u} [Tricategory.{x, w, v, u} B] [DD : DoublyDegenerate.{x, w, v, u} B]

lemma pt_unique_self : DD.pt_unique DD.pt = rfl := by apply Subsingleton.elim

/-- Objects are subsingleton when doubly degenerate. -/
instance instSubsingleton_obj : Subsingleton B where
  allEq X Y := by rw [DD.pt_unique X, DD.pt_unique Y]

/-- 1-cells are subsingleton when doubly degenerate. -/
instance instSubsingleton_hom (X Y : B) : Subsingleton (X ⟶ Y) where
  allEq f g := by rw [DD.line_unique f, DD.line_unique g]

/-- The unit 1-cell on `pt` equals the distinguished line. -/
lemma id_eq_line : (𝟙 DD.pt : DD.pt ⟶ DD.pt) = DD.line := by apply Subsingleton.allEq

/-- The line composes with itself to itself. -/
lemma line_comp_line : DD.line ≫ DD.line = DD.line := by apply Subsingleton.allEq

/-- The line equals `𝟙 pt ≫ 𝟙 pt`, giving the shape needed for horizontal
transports in the braided layer. -/
lemma line_eq_id_comp : DD.line = (𝟙 DD.pt : DD.pt ⟶ DD.pt) ≫ 𝟙 DD.pt := by
  apply Subsingleton.allEq

/-- Every 1-cell is an internal biequivalence, via 1-cell uniqueness.
Transport for triequivalence: equality of 1-cells yields the required
hom-bicategory equivalences by rewriting. -/
theorem isInternalBiequivalence {X Y : B} (f : X ⟶ Y) :
    TricategoryStruct.IsInternalBiequivalence f := by
  classical
  let g : Y ⟶ X := eqToHom (DD.pt_unique Y) ≫ DD.line ≫ eqToHom (DD.pt_unique X).symm
  refine ⟨g, ?_, ?_⟩
  · have h : f ≫ g = (𝟙 X : X ⟶ X) := Subsingleton.allEq _ _
    exact h ▸ Bicategory.IsEquivalent.refl _
  · have h : g ≫ f = (𝟙 Y : Y ⟶ Y) := Subsingleton.allEq _ _
    exact h ▸ Bicategory.IsEquivalent.refl _

/-- Any two objects are internally biequivalent. -/
theorem isInternallyBiequivalent (X Y : B) :
    TricategoryStruct.IsInternallyBiequivalent X Y := by
  let f : X ⟶ Y := eqToHom (DD.pt_unique X) ≫ DD.line ≫ eqToHom (DD.pt_unique Y).symm
  exact ⟨f, DD.isInternalBiequivalence f⟩

/-- The endomorphism type of 2-cells on `line`. Objects are 2-cells
`line ⟶ line`; morphisms are the corresponding 3-cells.
This is the canonical `EndMonoidal DD.line` from pinned Mathlib, so the
monoidal structure is inherited rather than rebuilt. -/
abbrev End2 : Type w := EndMonoidal DD.line

end DoublyDegenerate

end Tricategory
end CategoryTheory
