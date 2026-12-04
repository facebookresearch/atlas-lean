/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comma.Presheaf.ElementsSlice
import Mathlib.Data.Fin.VecNotation

/-!
# Clients of the slice/element-family equivalence

The abstract clients keep the object, morphism and value universes of the base category
independent and use both triangle identities and both components of the unit and counit.
The concrete clients use the constant functor `ℕ ⥤ Type` with value `Bool` and a map from
`Fin 3` whose fibres over `true` and `false` have different sizes.
-/

set_option autoImplicit false

open CategoryTheory

universe w v u

namespace ElementsSliceTests

open Functor.Elements

section Abstract

variable {C : Type u} [Category.{v} C] (A : C ⥤ Type w)

-- The equivalence exists for every functor to types, with independent universes.
example : Over A ≌ (A.Elements ⥤ Type w) := overEquivalence A

example : (overEquivalence A).functor = fibreFunctor A := rfl

example : (overEquivalence A).inverse = totalFunctor A := rfl

-- The fibre of `M` at `(X, a)` is the subtype of `M.left.obj X` over `a`.
example (M : Over A) (X : C) (a : A.obj X) :
    (fibre M).obj (A.elementsMk X a) = {x : M.left.obj X // M.hom.app X x = a} :=
  fibre_obj M _

example (M : Over A) : (fibreFunctor A).obj M = fibre M :=
  fibreFunctor_obj M

-- The restriction of a fibre along an arrow of elements is the original component map.
example (M : Over A) {e e' : A.Elements} (f : e ⟶ e') (x : (fibre M).obj e) :
    ((fibre M).map f x).1 = M.left.map f.hom x.1 :=
  fibre_map_apply_coe M f x

example {M M' : Over A} (φ : M ⟶ M') (e : A.Elements) (x : (fibre M).obj e) :
    (((fibreFunctor A).map φ).app e x).1 = φ.left.app e.obj x.1 :=
  fibreFunctor_map_app_apply_coe φ e x

-- The total functor is the dependent sum, with the original restriction maps.
example (N : A.Elements ⥤ Type w) (X : C) :
    (total N).obj X = ((a : A.obj X) × N.obj (A.elementsMk X a)) := rfl

example (N : A.Elements ⥤ Type w) {X Y : C} (f : X ⟶ Y) (a : A.obj X)
    (n : N.obj (A.elementsMk X a)) :
    (total N).map f ⟨a, n⟩ = ⟨A.map f a, N.map (homMk (x := A.elementsMk X a) f rfl) n⟩ :=
  total_map_apply N f a n

example (N : A.Elements ⥤ Type w) (X : C) (a : A.obj X) (n : N.obj (A.elementsMk X a)) :
    (totalπ N).app X ⟨a, n⟩ = a :=
  totalπ_app_apply N X ⟨a, n⟩

example (N : A.Elements ⥤ Type w) (X : C) (z : (total N).obj X) :
    ((totalFunctor A).obj N).hom.app X z = z.1 := by
  rw [totalFunctor_obj_hom, totalπ_app_apply]

example (N : A.Elements ⥤ Type w) : ((totalFunctor A).obj N).left = total N :=
  totalFunctor_obj_left N

example {N N' : A.Elements ⥤ Type w} (τ : N ⟶ N') (X : C) (z : (total N).obj X) :
    ((totalFunctor A).map τ).left.app X z = ⟨z.1, τ.app (A.elementsMk X z.1) z.2⟩ :=
  totalFunctor_map_left_app_apply N τ X z

-- Two values restricted along arrows with the same underlying arrow agree.
example (N : A.Elements ⥤ Type w) {e : A.Elements} {Y : C} {b : A.obj Y}
    (f₁ f₂ : e ⟶ A.elementsMk Y b) (h : f₁.hom = f₂.hom) (n : N.obj e) :
    N.map f₁ n = N.map f₂ n := by
  have := sigma_map_eq N f₁ f₂ h n
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact this

-- Both components of the unit, and their composite.
example (M : Over A) (X : C) (x : M.left.obj X) :
    ((overEquivalence A).unitIso.hom.app M).left.app X x = ⟨M.hom.app X x, x, rfl⟩ := by
  rw [overEquivalence_unitIso_hom_app, isoTotalFibre_hom_left_app_apply]

example (M : Over A) (X : C) (z : (total (fibre M)).obj X) :
    ((overEquivalence A).unitIso.inv.app M).left.app X z = z.2.1 := by
  rw [overEquivalence_unitIso_inv_app, isoTotalFibre_inv_left_app_apply]

example (M : Over A) (X : C) (x : M.left.obj X) :
    (isoTotalFibre M).inv.left.app X ((isoTotalFibre M).hom.left.app X x) = x := by
  rw [isoTotalFibre_hom_left_app_apply, isoTotalFibre_inv_left_app_apply]

-- Both components of the counit.
example (N : A.Elements ⥤ Type w) (e : A.Elements) (n : N.obj e) :
    ((overEquivalence A).counitIso.inv.app N).app e n = ⟨⟨e.val, n⟩, rfl⟩ := by
  rw [overEquivalence_counitIso_inv_app, fibreTotalIso_inv_app_apply]

example (N : A.Elements ⥤ Type w) {X : C} (a : A.obj X) (n : N.obj (A.elementsMk X a)) :
    ((overEquivalence A).counitIso.hom.app N).app (A.elementsMk X a) ⟨⟨a, n⟩, rfl⟩ = n := by
  rw [overEquivalence_counitIso_hom_app, fibreTotalIso_hom_app_apply]

-- The `@[simp]` lemmas compute fibre maps, total maps and the components of `isoTotalFibre` and
-- `fibreTotalIso`.
example {M M' : Over A} (φ : M ⟶ M') {e e' : A.Elements} (f : e ⟶ e') (x : (fibre M).obj e) :
    (((fibreFunctor A).map φ).app e' ((fibre M).map f x)).1 =
      M'.left.map f.hom (φ.left.app e.obj x.1) := by
  simp

example (M : Over A) {e e' e'' : A.Elements} (f : e ⟶ e') (g : e' ⟶ e'') (x : (fibre M).obj e) :
    ((fibre M).map g ((fibre M).map f x)).1 = M.left.map (f.hom ≫ g.hom) x.1 := by
  simp

example (N : A.Elements ⥤ Type w) {X Y : C} (f : X ⟶ Y) (a : A.obj X)
    (n : N.obj (A.elementsMk X a)) :
    (totalπ N).app Y ((total N).map f ⟨a, n⟩) = A.map f a := by
  simp

example {N N' : A.Elements ⥤ Type w} (τ : N ⟶ N') {X : C} (a : A.obj X)
    (n : N.obj (A.elementsMk X a)) :
    ((totalFunctor A).map τ).left.app X ⟨a, n⟩ = ⟨a, τ.app (A.elementsMk X a) n⟩ := by
  simp

example (M : Over A) (X : C) (x : M.left.obj X) :
    ((isoTotalFibre M).hom.left.app X x).2.1 = x := by
  simp

example (M : Over A) (X : C) (x : M.left.obj X) :
    (isoTotalFibre M).inv.left.app X ((isoTotalFibre M).hom.left.app X x) = x := by
  simp

example (N : A.Elements ⥤ Type w) {X : C} (a : A.obj X) (n : N.obj (A.elementsMk X a)) :
    ((fibreTotalIso N).inv.app (A.elementsMk X a) n).1 = ⟨a, n⟩ := by
  simp

example (N : A.Elements ⥤ Type w) {X : C} (a : A.obj X) (n : N.obj (A.elementsMk X a))
    (τ : N ⟶ N) :
    τ.app (A.elementsMk X a) ((fibreTotalIso N).hom.app (A.elementsMk X a) ⟨⟨a, n⟩, rfl⟩) =
      τ.app (A.elementsMk X a) n := by
  rw [fibreTotalIso_hom_app_apply]

-- The two triangle identities.
example (M : Over A) :
    (fibreFunctor A).map ((isoTotalFibre M).hom) ≫ (fibreTotalIso (fibre M)).hom = 𝟙 _ :=
  (overEquivalence A).functor_unit_comp M

example (N : A.Elements ⥤ Type w) :
    (isoTotalFibre ((totalFunctor A).obj N)).hom ≫ (totalFunctor A).map (fibreTotalIso N).hom =
      𝟙 _ :=
  (overEquivalence A).unit_inverse_comp N

end Abstract

section Concrete

/-- The constant functor `ℕ ⥤ Type` with value `Bool`. -/
private abbrev boolFunctor : ℕ ⥤ Type := (Functor.const ℕ).obj Bool

/-- The map `Fin 3 → Bool` sending `0, 1` to `true` and `2` to `false`, as an object over the
constant functor. -/
private abbrev parity : Over boolFunctor :=
  Over.mk ((Functor.const ℕ).map (TypeCat.ofHom ![true, true, false]))

-- The fibre over `true` contains `0` and `1`, which differ, and `2` lies over `false`.
example : (⟨(0 : Fin 3), rfl⟩ : (fibre parity).obj (boolFunctor.elementsMk 0 true)) ≠
    ⟨(1 : Fin 3), rfl⟩ := fun h ↦
  (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val h)

example (x : (fibre parity).obj (boolFunctor.elementsMk 5 false)) : x.1 = (2 : Fin 3) :=
  (by decide : ∀ y : Fin 3, ![true, true, false] y = false → y = 2) x.1 x.2

-- The unit sends `2` to the element `false` with its fibre value `2`.
example : ((overEquivalence boolFunctor).unitIso.hom.app parity).left.app 4 (2 : Fin 3) =
    ⟨false, (2 : Fin 3), rfl⟩ := by
  rw [overEquivalence_unitIso_hom_app, isoTotalFibre_hom_left_app_apply]
  rfl

-- An arrow of elements `(0, true) ⟶ (7, true)` restricts the fibre value `1` to `1`.
example : ((fibre parity).map (homMk (x := boolFunctor.elementsMk 0 true)
    (y := boolFunctor.elementsMk 7 true) (homOfLE (by decide)) rfl) ⟨(1 : Fin 3), rfl⟩).1 =
      (1 : Fin 3) := by
  rw [fibre_map_apply_coe]
  rfl

-- The total functor of the fibres recovers `Fin 3` together with the values over `A`.
example : ((overEquivalence boolFunctor).unitIso.inv.app parity).left.app 3
    ⟨true, (0 : Fin 3), rfl⟩ = (0 : Fin 3) := by
  rw [overEquivalence_unitIso_inv_app, isoTotalFibre_inv_left_app_apply]

end Concrete

end ElementsSliceTests
