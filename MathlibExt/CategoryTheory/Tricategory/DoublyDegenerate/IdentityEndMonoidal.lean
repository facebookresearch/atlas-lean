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

public import MathlibExt.CategoryTheory.Tricategory.DoublyDegenerate.IdentityEnd
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Doubly-degenerate identity-end monoidal bridge

Eugenia Cheng and Nick Gurski, *The periodic table of n-categories for low
dimensions II: degenerate tricategories*, Cahiers de Topologie et Géométrie
Différentielle Catégoriques 52(2) (2011), 82--125, arXiv:0706.2307,
Numdam `CTGDC_2011__52_2_82_0`. Section 2.3 (printed pp. 107--108) shows that a
doubly-degenerate tricategory has a single object and a single 1-cell up to
equality, so its 2-endomorphisms can be read either on the distinguished line
or on the identity 1-cell.

For `DD : Tricategory.DoublyDegenerate B`, this module uses the canonical
endomorphism monoidal structures on `DD.End2` (the canonical
`CategoryTheory.EndMonoidal DD.line` carrier `DD.line ⟶ DD.line`, with the
pinned Mathlib bicategory-end monoidal instance) and on
`DD.IdEnd := (𝟙 DD.pt ⟶ 𝟙 DD.pt)` (Mathlib `Bicategory.End`, with no
transported instance, hence no diamond). The
equality-induced functor `endToId : DD.End2 ⥤ DD.IdEnd` is monoidal by path
induction on `DD.id_eq_line`. Object tensor, unit, and morphism tensor
projections are pinned through the accepted 1-cell equality `DD.id_eq_line`
via the explicit type equality `idEnd_type_eq` plus `cast` (unit, objects,
using Lean core `cast_heq` and `eq_cast_iff_heq`) and `HEq` (morphisms and
bridges, where dependence requires it).

## Main definitions

* `idEnd_type_eq` — the explicit type equality `IdEnd = End2` via
  `congrArg _ DD.id_eq_line`.
* `transportEnd_inverse_obj_heq`, `transportEnd_inverse_map_heq` — general
  `HEq` projections for the inverse of `transportEnd`, by path induction.
* `endEquivInverse_obj_heq`, `endEquivInverse_map_heq` — inverse `HEq`
  projections for `endEquivIdEnd`.
* `endToId_monoidal` — the equality-induced `endToId` is monoidal against the
  canonical structures, by path induction on `DD.id_eq_line.symm`; the smallest
  named monoidal bridge X8 needs, with no `MonoidalCategory` diamond.
* `idEnd_tensorUnit_heq`, `idEnd_tensorObj_heq`, `idEnd_tensorHom_heq` —
  `HEq` projections for unit, objects, and morphisms against the canonical
  structures, by path induction on `DD.id_eq_line`.
* `idEnd_tensorUnit_cast`, `idEnd_tensorObj_cast` — unit and object tensor as
  explicit `cast`s through `idEnd_type_eq` (hence through `DD.id_eq_line`),
  via Lean core `cast_heq` and `eq_cast_iff_heq.mpr`.

## Nonclaims

No braiding is defined here. No `Subsingleton` is asserted for 2-cells or
3-cells. No transported `MonoidalCategory` instance is placed on `IdEnd`; the
canonical `Bicategory.End` structure is used, so there is no instance diamond.
This equality transport is legitimate for the monoidal bridge only; it is not
used to make later trihomomorphism monoidality or braidedness tautological.
No monoidal structure is placed on trihomomorphism comparison functors here.
-/

@[expose] public section

namespace CategoryTheory
namespace Tricategory
namespace DoublyDegenerate

open MonoidalCategory

universe x w v u

variable {B : Type u} [Tricategory.{x, w, v, u} B] [DD : DoublyDegenerate.{x, w, v, u} B]

/-- Explicit type equality `IdEnd = End2` through `DD.id_eq_line`. -/
theorem idEnd_type_eq : (IdEnd (B := B)) = (DD.End2) :=
  congrArg (fun f : DD.pt ⟶ DD.pt => (f ⟶ f)) DD.id_eq_line

/-- General `HEq` projection for the inverse of `transportEnd`, by path
induction on the 1-cell equality variable. -/
theorem transportEnd_inverse_obj_heq (f g : DD.pt ⟶ DD.pt) (h : f = g)
    (Y : g ⟶ g) :
    HEq ((transportEnd f g h).inverse.obj Y) Y := by
  cases h
  exact HEq.rfl

/-- General `HEq` projection for the inverse map of `transportEnd`. -/
theorem transportEnd_inverse_map_heq (f g : DD.pt ⟶ DD.pt) (h : f = g)
    {Y Z : g ⟶ g} (Γ : Y ⟶ Z) :
    HEq ((transportEnd f g h).inverse.map Γ) Γ := by
  cases h
  exact HEq.rfl

/-- Inverse `HEq` projection for `endEquivIdEnd`. -/
theorem endEquivInverse_obj_heq (X : IdEnd (B := B)) :
    HEq ((endEquivIdEnd (B := B)).inverse.obj X) X :=
  transportEnd_inverse_obj_heq _ _ _ _

/-- Inverse map `HEq` projection for `endEquivIdEnd`. -/
theorem endEquivInverse_map_heq {X Y : IdEnd (B := B)} (f : X ⟶ Y) :
    HEq ((endEquivIdEnd (B := B)).inverse.map f) f :=
  transportEnd_inverse_map_heq _ _ _ _

/-- General monoidality of the equality-transport functor, by path induction
on a free 1-cell equality. This public helper lets `endToId_monoidal`
specialize to `DD.id_eq_line.symm` without dependent elimination on the
`DoublyDegenerate` line projection; it is not a global instance. -/
@[instance_reducible]
def transportEnd_monoidal (f g : DD.pt ⟶ DD.pt) (h : f = g) :
    (transportEnd f g h).functor.Monoidal := by
  subst h
  exact inferInstanceAs ((𝟭 (f ⟶ f)).Monoidal)

/-- General unit `HEq` for the canonical endomorphism monoidal structures, by
path induction on a free 1-cell equality. -/
private theorem transportEnd_unit_heq (f g : DD.pt ⟶ DD.pt) (h : f = g) :
    HEq (𝟙_ (f ⟶ f) : (f ⟶ f)) (𝟙_ (g ⟶ g) : (g ⟶ g)) := by
  cases h
  exact HEq.rfl

/-- General object-tensor `HEq` for the inverse transport, stated with
`transportEnd g f h.symm` so that `f = 𝟙 DD.pt`, `g = DD.line`,
`h = DD.id_eq_line` specializes definitionally to `endEquivIdEnd`. -/
private theorem transportEnd_symm_inverse_obj_tensor_heq
    (f g : DD.pt ⟶ DD.pt) (h : f = g) (X Y : (f ⟶ f)) :
    HEq (X ⊗ Y : (f ⟶ f))
      (((transportEnd g f h.symm).inverse.obj X) ⊗
        ((transportEnd g f h.symm).inverse.obj Y) : (g ⟶ g)) := by
  cases h
  exact HEq.rfl

/-- General morphism-tensor `HEq` for the inverse transport, same orientation. -/
private theorem transportEnd_symm_inverse_map_tensor_heq
    (f g : DD.pt ⟶ DD.pt) (h : f = g)
    {W X Y Z : (f ⟶ f)} (f₁ : W ⟶ X) (g₁ : Y ⟶ Z) :
    HEq (f₁ ⊗ₘ g₁ : W ⊗ Y ⟶ X ⊗ Z)
      (((transportEnd g f h.symm).inverse.map f₁) ⊗ₘ
        ((transportEnd g f h.symm).inverse.map g₁)) := by
  cases h
  exact HEq.rfl

/-- Equality-induced `endToId` is monoidal against the canonical endomorphism
structures, via the free-equality transport. This is the smallest
named monoidal bridge X8 needs. -/
instance endToId_monoidal : (endToId (B := B)).Monoidal := by
  unfold endToId endEquivIdEnd
  exact transportEnd_monoidal _ _ _

/-- Unit `HEq` projection against the canonical structures, via the
free-equality transport specialized to `DD.id_eq_line`. -/
theorem idEnd_tensorUnit_heq :
    HEq (𝟙_ (IdEnd (B := B)) : IdEnd (B := B)) (𝟙 DD.line : DD.End2) :=
  transportEnd_unit_heq _ _ DD.id_eq_line

/-- Unit as an explicit `cast` through `idEnd_type_eq` (hence through
`DD.id_eq_line`), via Lean core `eq_cast_iff_heq`. -/
theorem idEnd_tensorUnit_cast :
    (𝟙_ (IdEnd (B := B)) : IdEnd (B := B)) =
      cast idEnd_type_eq.symm (𝟙 DD.line : DD.End2) :=
  eq_cast_iff_heq.mpr idEnd_tensorUnit_heq

/-- Object tensor `HEq` projection against the canonical structures, via the
free-equality inverse transport specialized to `DD.id_eq_line`. -/
theorem idEnd_tensorObj_heq (X Y : IdEnd (B := B)) :
    HEq (X ⊗ Y : IdEnd (B := B))
      ((endEquivIdEnd (B := B)).inverse.obj X ⊗
        (endEquivIdEnd (B := B)).inverse.obj Y : DD.End2) :=
  transportEnd_symm_inverse_obj_tensor_heq _ _ DD.id_eq_line X Y

/-- Object tensor as an explicit `cast` through `idEnd_type_eq`. -/
theorem idEnd_tensorObj_cast (X Y : IdEnd (B := B)) :
    (X ⊗ Y : IdEnd (B := B)) =
      cast idEnd_type_eq.symm
        ((cast idEnd_type_eq X) ⊗ (cast idEnd_type_eq Y) : DD.End2) := by
  have hHEq : HEq (X ⊗ Y : IdEnd (B := B))
      ((cast idEnd_type_eq X) ⊗ (cast idEnd_type_eq Y) : DD.End2) := by
    have hBase := idEnd_tensorObj_heq X Y
    have hX : HEq ((endEquivIdEnd (B := B)).inverse.obj X)
        (cast idEnd_type_eq X) := by
      have h1 : HEq ((endEquivIdEnd (B := B)).inverse.obj X) X :=
        endEquivInverse_obj_heq X
      have h2 : HEq (cast idEnd_type_eq X) X :=
        cast_heq idEnd_type_eq X
      exact h1.trans h2.symm
    have hY : HEq ((endEquivIdEnd (B := B)).inverse.obj Y)
        (cast idEnd_type_eq Y) := by
      have h1 : HEq ((endEquivIdEnd (B := B)).inverse.obj Y) Y :=
        endEquivInverse_obj_heq Y
      have h2 : HEq (cast idEnd_type_eq Y) Y :=
        cast_heq idEnd_type_eq Y
      exact h1.trans h2.symm
    have hXeq : (endEquivIdEnd (B := B)).inverse.obj X =
        cast idEnd_type_eq X :=
      eq_of_heq hX
    have hYeq : (endEquivIdEnd (B := B)).inverse.obj Y =
        cast idEnd_type_eq Y :=
      eq_of_heq hY
    have hCong : (endEquivIdEnd (B := B)).inverse.obj X ⊗
          (endEquivIdEnd (B := B)).inverse.obj Y =
        (cast idEnd_type_eq X) ⊗ (cast idEnd_type_eq Y) := by
      rw [hXeq, hYeq]
    have hHEqBase : HEq
        ((endEquivIdEnd (B := B)).inverse.obj X ⊗
          (endEquivIdEnd (B := B)).inverse.obj Y : DD.End2)
        ((cast idEnd_type_eq X) ⊗ (cast idEnd_type_eq Y) : DD.End2) := by
      rw [hCong]
    exact hBase.trans hHEqBase
  exact eq_cast_iff_heq.mpr hHEq

/-- Morphism tensor `HEq` projection against the canonical structures, via the
free-equality inverse transport. Dependence of 3-cells on 2-cell boundaries
requires `HEq` rather than an explicit cast. -/
theorem idEnd_tensorHom_heq {W X Y Z : IdEnd (B := B)} (f : W ⟶ X) (g : Y ⟶ Z) :
    HEq (f ⊗ₘ g : W ⊗ Y ⟶ X ⊗ Z)
      ((endEquivIdEnd (B := B)).inverse.map f ⊗ₘ
        (endEquivIdEnd (B := B)).inverse.map g) :=
  transportEnd_symm_inverse_map_tensor_heq _ _ DD.id_eq_line f g

end DoublyDegenerate
end Tricategory
end CategoryTheory
