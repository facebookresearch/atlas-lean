/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Duality.Co

/-!
# `TriDual.Co` focused tests

Focused orientation and API checks for `T^{co}`: 1-cells shared (not `Op`),
3-cells reversed, both whiskering directions unchanged, associator and unitor
transport through `equivalenceCo`, `.hom`-side inversion of the pentagonator
and each unit-comparison family (`μ`, `λ`, `ρ`), one pentagon and one unit
naturality mirror, explicit `tricategoryCells` / `tricategory` def usage, the
`k5` and both non-symmetric unit axioms, and no global `Tricategory (Co B)`
instance.

`.inv`-side mirrors, exhaustive naturality copies, repeated structure-field
`rfl` projections, and redundant full-construction field copies are omitted:
production `Co.lean` examples already pin those definitional equalities.
-/

namespace CategoryTheory.TriDual.CoTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData CategoryTheory.TricategoryCells TriDual

universe x w v u

variable {B : Type u} [Tricategory.{x, w, v, u} B]
variable {a b c d e z : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}

/-! ### Carrier: 1-cells shared, 3-cells reversed -/

example (a b : B) : (Co.of a ⟶ Co.of b) = (a ⟶ b) := rfl

example {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    @Quiver.Hom (f ⟶ g)
      (@CategoryTheory.Co.homCategory ((a : B) ⟶ b) _ f g).toCategoryStruct.toQuiver η θ
      = (θ ⟶ η) := rfl

/-! ### Whiskering does not swap -/

example (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    whiskerLeft₂ (B := Co B) f η = whiskerLeft₂ (B := B) f η := rfl

example {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    whiskerRight₂ (B := Co B) η h = whiskerRight₂ (B := B) η h := rfl

/-! ### Associator and unitors via equivalenceCo -/

example :
    TricategoryData.associator (B := Co B) (a := Co.of a) (b := Co.of b)
        (c := Co.of c) (d := Co.of d) =
      Pseudofunctor.equivalenceCo
        (TricategoryData.associator (B := B) (a := a) (b := b) (c := c) (d := d)) := rfl

example :
    TricategoryData.leftUnitor (B := Co B) (a := Co.of a) (b := Co.of b) =
      Pseudofunctor.equivalenceCo (TricategoryData.leftUnitor (B := B) (a := a) (b := b)) := rfl

/-! ### π μ λ ρ inverted, no exchange (`.hom` side; `.inv` is production-pinned) -/

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (Co.pentagonatorCo (B := B) (a := a) (b := b) (c := c) (d := d) (e := e)
        (Co.of f) (Co.of g) (Co.of h) (Co.of i)).hom =
      (TricategoryCells.pentagonator (B := B) f g h i).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.unitorCo (B := B) (Co.of f) (Co.of g)).hom =
      (TricategoryCells.unitor (B := B) f g).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.leftUnitorCompCo (B := B) (Co.of f) (Co.of g)).hom =
      (TricategoryCells.leftUnitorComp (B := B) f g).inv := rfl

example (f : a ⟶ b) (g : b ⟶ c) :
    (Co.rightUnitorCompCo (B := B) (Co.of f) (Co.of g)).hom =
      (TricategoryCells.rightUnitorComp (B := B) f g).inv := rfl

/-! ### Naturality via Iso inverse mirror: one pentagon, one unit -/

example (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (Co.pentSrcNatIso' (B := B) u₁ u₂ u₃ u₄).hom = pentSrcNat (B := B) u₁ u₂ u₃ u₄ := rfl

example (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (Co.unitSrcNatIso' (B := B) u₁ u₂).hom = unitSrcNat (B := B) u₁ u₂ := rfl

/-! ### tricategoryCells pins explicit def, not typeclass -/

example (a b c d e : B) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (Co.tricategoryCells (B := B)).pentagonator f g h i =
      Co.pentagonatorCo (B := B) (Co.of f) (Co.of g) (Co.of h) (Co.of i) := rfl

/-! ### Axioms are inverses: k5 and both non-symmetric units -/

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    Co.k5Iso (B := B) f g h i j =
      Iso.ext (Tricategory.k5 (B := B) f g h i j) := rfl

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Co.unit₂Iso (B := B) f g h =
      Iso.ext (Tricategory.unit_left (B := B) f g h) := rfl

example (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Co.unit₃Iso (B := B) f g h =
      Iso.ext (Tricategory.unit_right (B := B) f g h) := rfl

/-! ### Explicit tricategory def usage -/

example (a b c d e z : B) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) (j : e ⟶ z) :
    (Co.tricategory (B := B)).k5 (Co.of f) (Co.of g) (Co.of h) (Co.of i) (Co.of j) =
      congrArg Iso.inv (Co.k5Iso (B := B) f g h i j) := rfl

/-! ### Instance safety: no global Tricategory instance for Co -/

-- Co is a plain `def`, not reducible, so typeclass search must not synthesize
-- `Tricategory (Co B)` from `Tricategory B`. We assert explicit use required via
-- a stable `fail_if_success` inference test.

example : True := by
  fail_if_success exact inferInstanceAs (Tricategory (Co B))
  exact True.intro

end CategoryTheory.TriDual.CoTests
