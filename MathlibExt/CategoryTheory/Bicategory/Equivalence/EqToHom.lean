/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.EqToHom

/-!
# Equality-induced adjoint equivalences in a bicategory

Object equality supplies the equality-induced 1-cells in both directions.
The chosen unit is the identity equivalence's inverse right unitor, and the
counit is the native adjointification of the raw right unitor.

The construction uses native equality-induced one-cells and bicategorical
adjointification.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- Equality of objects induces an adjoint equivalence, retaining the chosen
identity-equivalence unit and the native corrected counit. -/
def eqToEquiv {a b : C} (h : a = b) : a ≌ b := by
  cases h
  exact mkOfAdjointifyCounit (ρ_ (𝟙 a)).symm (ρ_ (𝟙 a))

/-- The forward cell is induced by the given object equality. -/
@[simp]
theorem eqToEquiv_hom {a b : C} (h : a = b) :
    (eqToEquiv h).hom = eqToHom h := by
  cases h
  rfl

/-- The inverse cell is induced by the symmetric object equality. -/
@[simp]
theorem eqToEquiv_inv {a b : C} (h : a = b) :
    (eqToEquiv h).inv = eqToHom h.symm := by
  cases h
  rfl

/-- The unit remains the native inverse right-unitor Iso across transport. -/
theorem eqToEquiv_unit_heq {a b : C} (h : a = b) :
    HEq (eqToEquiv h).unit (ρ_ (𝟙 a)).symm := by
  cases h
  rfl

/-- The counit is the actual native adjointification, not the raw unitor. -/
theorem eqToEquiv_counit_heq {a b : C} (h : a = b) :
    HEq (eqToEquiv h).counit
      (Bicategory.adjointifyCounit (ρ_ (𝟙 a)).symm (ρ_ (𝟙 a))) := by
  cases h
  rfl

end CategoryTheory.Bicategory.Equivalence
