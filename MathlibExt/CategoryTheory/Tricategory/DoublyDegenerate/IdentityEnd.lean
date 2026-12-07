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

public import MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.Basic

/-!
# Doubly-degenerate line versus identity end

Eugenia Cheng and Nick Gurski, *The periodic table of n-categories for low
dimensions II: degenerate tricategories*, Cahiers de Topologie et Géométrie
Différentielle Catégoriques 52(2) (2011), 82--125, arXiv:0706.2307,
Numdam `CTGDC_2011__52_2_82_0`. Section 2.3 (printed pp. 107--108) shows that a
doubly-degenerate tricategory has a single object and a single 1-cell up to
equality, so its 2-endomorphisms can be read either on the distinguished line
or on the identity 1-cell.

For `DD : Tricategory.DoublyDegenerate B`, this module constructs the minimal
equality-induced categorical bridge between the accepted source category
`DD.End2 := DD.line ⟶ DD.line` and the identity-1-cell endomorphism category
`(𝟙 DD.pt ⟶ 𝟙 DD.pt)`, using only the accepted 1-cell equality
`DD.id_eq_line`. The construction is by path induction on a general 1-cell
equality (`transportEnd`); no `Subsingleton` assumption on 2-cell or 3-cell
carriers is introduced.

## Main definitions

* `IdEnd` — the identity-1-cell endomorphism category
  `(𝟙 DD.pt : DD.pt ⟶ DD.pt) ⟶ 𝟙 DD.pt`.
* `transportEnd` — for `h : f = g`, the category equivalence
  `(f ⟶ f) ≌ (g ⟶ g)` by path induction.
* `idEndEquivEnd` — the equivalence `IdEnd ≌ DD.End2` from `DD.id_eq_line`.
* `endEquivIdEnd` — the reverse equivalence `DD.End2 ≌ IdEnd`, by transport
  along `DD.id_eq_line.symm`.
* `idToEnd`, `endToId` — the paired functors underlying the equivalences,
  with object/morphism projection lemmas and `IsEquivalence` instances for X8
  (faithfulness/fullness/essential surjectivity follow from `IsEquivalence`
  via Mathlib's projection instances, so no separate instances are declared).

## Nonclaims

No monoidal equivalence is defined here. Later monoidal work uses the
canonical Mathlib `EndMonoidal` structure on `DD.End2`; transporting that
structure across this bridge is a separate downstream obligation. This module
exposes only the categorical equivalence needed by X8.
No `Subsingleton` is asserted for 2-cells or 3-cells.
-/

@[expose] public section

namespace CategoryTheory
namespace Tricategory
namespace DoublyDegenerate

universe x w v u

variable {B : Type u} [Tricategory.{x, w, v, u} B] [DD : DoublyDegenerate.{x, w, v, u} B]

/-- Identity-1-cell endomorphism type. Objects are 2-cells `𝟙 pt ⟶ 𝟙 pt`;
morphisms are the corresponding 3-cells. -/
abbrev IdEnd : Type w := (𝟙 DD.pt : DD.pt ⟶ DD.pt) ⟶ 𝟙 DD.pt

/-- Equality transport of endomorphism categories by path induction on a 1-cell
equality. This uses only the given equality of 1-cells, never a subsingleton
assumption on 2- or 3-cells. -/
def transportEnd (f g : DD.pt ⟶ DD.pt) (h : f = g) : (f ⟶ f) ≌ (g ⟶ g) :=
  Eq.rec (motive := fun g _ => (f ⟶ f) ≌ (g ⟶ g)) Equivalence.refl h

@[simp] theorem transportEnd_refl (f : DD.pt ⟶ DD.pt) :
    transportEnd f f rfl = Equivalence.refl :=
  rfl

/-- Object projection: the transported object is heterogeneously equal to the
input. -/
theorem transportEnd_obj_heq (f g : DD.pt ⟶ DD.pt) (h : f = g) (X : f ⟶ f) :
    HEq ((transportEnd f g h).functor.obj X) X := by
  cases h
  exact HEq.rfl

/-- Object projection as an explicit cast. -/
theorem transportEnd_obj_cast (f g : DD.pt ⟶ DD.pt) (h : f = g) (X : f ⟶ f) :
    (transportEnd f g h).functor.obj X = h ▸ X := by
  cases h
  rfl

/-- Morphism projection: the transported 3-cell is heterogeneously equal to the
input. -/
theorem transportEnd_map_heq (f g : DD.pt ⟶ DD.pt) (h : f = g)
    {X Y : f ⟶ f} (Γ : X ⟶ Y) :
    HEq ((transportEnd f g h).functor.map Γ) Γ := by
  cases h
  exact HEq.rfl

/-- The transport functor is an equivalence; faithfulness, fullness, and
essential surjectivity follow from this via Mathlib's `IsEquivalence`
projection instances, so no separate instances are declared. -/
instance transportEnd_isEquivalence (f g : DD.pt ⟶ DD.pt) (h : f = g) :
    (transportEnd f g h).functor.IsEquivalence := by
  cases h
  infer_instance

/-- The identity-end to line-end equivalence from the accepted 1-cell equality. -/
def idEndEquivEnd : IdEnd (B := B) ≌ DD.End2 :=
  transportEnd (𝟙 DD.pt) DD.line DD.id_eq_line

/-- The line-end to identity-end equivalence, transport along the symmetric equality. -/
def endEquivIdEnd : DD.End2 ≌ IdEnd (B := B) :=
  transportEnd DD.line (𝟙 DD.pt) DD.id_eq_line.symm

/-- Functor from the identity end to the line end. -/
def idToEnd : IdEnd (B := B) ⥤ DD.End2 :=
  idEndEquivEnd.functor

/-- Functor from the line end to the identity end. -/
def endToId : DD.End2 ⥤ IdEnd (B := B) :=
  endEquivIdEnd.functor

theorem idToEnd_obj_heq (X : IdEnd (B := B)) : HEq (idToEnd.obj X) X :=
  transportEnd_obj_heq _ _ _ _

theorem idToEnd_map_heq {X Y : IdEnd (B := B)} (Γ : X ⟶ Y) :
    HEq (idToEnd.map Γ) Γ :=
  transportEnd_map_heq _ _ _ _

theorem endToId_obj_heq (X : DD.End2) : HEq (endToId.obj X) X :=
  transportEnd_obj_heq _ _ _ _

theorem endToId_map_heq {X Y : DD.End2} (Γ : X ⟶ Y) :
    HEq (endToId.map Γ) Γ :=
  transportEnd_map_heq _ _ _ _

/-- The identity-to-line functor is an equivalence for X8; faithfulness,
fullness, and essential surjectivity are obtained from this via Mathlib's
`IsEquivalence` projection instances. -/
instance idToEnd_isEquivalence : idToEnd (B := B).IsEquivalence :=
  transportEnd_isEquivalence _ _ _

/-- The line-to-identity functor is an equivalence for X8; faithfulness,
fullness, and essential surjectivity are obtained from this via Mathlib's
`IsEquivalence` projection instances. -/
instance endToId_isEquivalence : endToId (B := B).IsEquivalence :=
  transportEnd_isEquivalence _ _ _

end DoublyDegenerate
end Tricategory
end CategoryTheory
