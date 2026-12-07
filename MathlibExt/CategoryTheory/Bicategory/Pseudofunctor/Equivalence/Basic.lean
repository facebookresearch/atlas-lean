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

/-!
# Symmetry for bicategorical equivalences

Mathlib defines `Bicategory.Equivalence` as an adjoint equivalence between two
objects of a bicategory, with a left triangle identity as field and the right
triangle available as `Equivalence.right_triangle`. It has no `symm`.

This file supplies the symmetry operation obtained by swapping `hom`/`inv` and
`unit`/`counit` and transporting the triangle identity via
`rightZigzagIso_symm`. It also provides the canonical adjunction underlying an
equivalence.

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.symm` – the inverse adjoint equivalence
  `b ≌ a` of `a ≌ b`, canonical.
* `CategoryTheory.Bicategory.Equivalence.symm'` – compatibility alias for `symm`.
* `Equivalence.symm_hom`, `symm_inv`, `symm_unit`, `symm_counit` – `simp` projections
  for `symm`.
* `Equivalence.symm'_hom`, `Equivalence.symm'_inv` – `simp` projections for `symm'`.
* `CategoryTheory.Bicategory.Equivalence.toAdjunction` – the adjunction
  `e.hom ⊣ e.inv` underlying an equivalence.
* `Equivalence.toAdjunction_unit`, `Equivalence.toAdjunction_counit` – `simp`
  projections.

The whiskering-dependent APIs (`equivPfWhiskerLeft`) live in a companion
module and are excluded here to keep `Basic` free of whiskering imports.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {a b : C}

namespace Bicategory

/-- The inverse of an adjoint equivalence, as an adjoint equivalence.

Mathlib has no `symm` for `Bicategory.Equivalence`: swapping `hom`/`inv` needs
the right triangle identity, which is not a field. It is available as
`Equivalence.right_triangle`, and `rightZigzagIso_symm` converts it to the
required left triangle for the swapped data. -/
def Equivalence.symm (e : a ≌ b) : b ≌ a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm
  left_triangle := by
    rw [← rightZigzagIso_symm, e.right_triangle]
    ext
    simp

@[simp] lemma Equivalence.symm_hom (e : a ≌ b) : e.symm.hom = e.inv :=
  rfl

@[simp] lemma Equivalence.symm_inv (e : a ≌ b) : e.symm.inv = e.hom :=
  rfl

@[simp] lemma Equivalence.symm_unit (e : a ≌ b) : e.symm.unit = e.counit.symm :=
  rfl

@[simp] lemma Equivalence.symm_counit (e : a ≌ b) : e.symm.counit = e.unit.symm :=
  rfl

/-- Compatibility alias for `Equivalence.symm`, preserving compatible spelling. -/
def Equivalence.symm' (e : a ≌ b) : b ≌ a := e.symm

@[simp] lemma Equivalence.symm'_hom (e : a ≌ b) : e.symm'.hom = e.inv :=
  rfl

@[simp] lemma Equivalence.symm'_inv (e : a ≌ b) : e.symm'.inv = e.hom :=
  rfl

@[simp] lemma Equivalence.symm'_unit (e : a ≌ b) : e.symm'.unit = e.counit.symm :=
  rfl

@[simp] lemma Equivalence.symm'_counit (e : a ≌ b) : e.symm'.counit = e.unit.symm :=
  rfl

/-- The adjunction underlying an adjoint equivalence. -/
def Equivalence.toAdjunction (e : a ≌ b) : e.hom ⊣ e.inv :=
  ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

@[simp] lemma Equivalence.toAdjunction_unit (e : a ≌ b) :
    e.toAdjunction.unit = e.unit.hom :=
  rfl

@[simp] lemma Equivalence.toAdjunction_counit (e : a ≌ b) :
    e.toAdjunction.counit = e.counit.hom :=
  rfl

/-- All four chosen adjoint-equivalence fields determine the entire equivalence. -/
theorem Equivalence.eq_of_fields (d e : a ≌ b)
    (hHom : d.hom = e.hom) (hInv : d.inv = e.inv)
    (hUnit : HEq d.unit e.unit) (hCounit : HEq d.counit e.counit) : d = e := by
  cases d
  cases e
  cases hHom
  cases hInv
  cases eq_of_heq hUnit
  cases eq_of_heq hCounit
  rfl

/-- Equal endpoints and all four complete chosen fields identify the whole equivalence. -/
theorem Equivalence.heq_of_fields {a₀ a₁ b₀ b₁ : C}
    (ha : a₀ = a₁) (hb : b₀ = b₁)
    (d : a₀ ≌ b₀) (e : a₁ ≌ b₁)
    (hHom : HEq d.hom e.hom) (hInv : HEq d.inv e.inv)
    (hUnit : HEq d.unit e.unit) (hCounit : HEq d.counit e.counit) : HEq d e := by
  cases ha
  cases hb
  exact heq_of_eq (Equivalence.eq_of_fields d e (eq_of_heq hHom) (eq_of_heq hInv) hUnit hCounit)

end Bicategory

end CategoryTheory
