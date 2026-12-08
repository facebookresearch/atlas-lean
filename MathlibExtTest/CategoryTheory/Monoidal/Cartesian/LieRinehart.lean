/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehart

/-!
Consumers for internal Lie–Rinehart rings and algebras in a braided cartesian monoidal category,
over commutative ring objects and with no closed or limit hypotheses: the stage-wise Mathlib
structures on generalized elements, used through Mathlib's API, the morphism-equation form of the
ring laws and, separately, of the scalar condition of an algebra, and the abelian example, whose
stage-wise bracket, action and anchor vanish.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LieRinehartTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] {L : C} [ModuleObj A L]
  {bracket : L ⊗ L ⟶ L} {anchor : L ⊗ A ⟶ A}

section Ring

variable (h : IsLieRinehartRing L bracket anchor) (T : C)

/-- At every stage the generalized functions and sections form a Mathlib Lie–Rinehart ring. -/
example : LieRinehartRing (h.Functions T) (h.Sections T) := inferInstance

example (x y : h.Sections T) :
    ⁅x, y⁆ = (lift (show T ⟶ L from x) (show T ⟶ L from y) ≫ bracket : T ⟶ L) :=
  h.sections_lie T x y

example (x : h.Sections T) (a : h.Functions T) :
    ⁅x, a⁆ = (lift (show T ⟶ L from x) (show T ⟶ A from a) ≫ anchor : T ⟶ A) :=
  h.sections_lie_functions T x a

/-- Mathlib's API applies at every stage: the left anchored Leibniz rule follows from
antisymmetry and the right one. -/
example (a : h.Functions T) (x y : h.Sections T) :
    ⁅a • x, y⁆ = a • ⁅x, y⁆ - ⁅y, a⁆ • x := by
  rw [← lie_skew (a • x) y, LieRinehartRing.leibniz_smul_right, ← lie_skew y x]
  module

variable {T}

example (x y : T ⟶ L) : lift y x ≫ bracket = -(lift x y ≫ bracket) := h.lie_skew x y

example (x y z : T ⟶ L) :
    lift x (lift y z ≫ bracket) ≫ bracket + lift y (lift z x ≫ bracket) ≫ bracket +
      lift z (lift x y ≫ bracket) ≫ bracket = 0 :=
  h.jacobi x y z

/-- The laws as equalities of morphisms at the generic elements. -/
example : LieRinehartEquations L bracket anchor :=
  (isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).1 h

example : lift (𝟙 L) (𝟙 L) ≫ bracket = 0 :=
  ((isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).1 h).lie_self

example (e : LieRinehartEquations L bracket anchor) : IsLieRinehartRing L bracket anchor :=
  (isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).2 e

/-- Substituting generalized elements into the generic Jacobi equation recovers the Jacobi
identity at those elements. -/
example (e : LieRinehartEquations L bracket anchor) (x y z : T ⟶ L) :
    lift x (lift y z ≫ bracket) ≫ bracket =
      lift (lift x y ≫ bracket) z ≫ bracket + lift y (lift x z ≫ bracket) ≫ bracket :=
  ((isLieRinehartRing_iff_lieRinehartEquations L bracket anchor).2 e).leibniz_lie x y z

end Ring

section Algebra

variable {i : R ⟶ A} [IsRingHom i] (T : C) (hA : IsLieRinehartAlgebra i L bracket anchor)

example (r : T ⟶ R) : algebraMap (T ⟶ R) (hA.Functions T) r = (r ≫ i : T ⟶ A) :=
  hA.algebraMap_functions T r

/-- The structure map is multiplicative: `(r * s) ≫ i = (r ≫ i) * (s ≫ i)`. -/
example (r s : T ⟶ R) :
    algebraMap (T ⟶ R) (hA.Functions T) (r * s) =
      algebraMap (T ⟶ R) (hA.Functions T) r * algebraMap (T ⟶ R) (hA.Functions T) s :=
  map_mul _ r s

/-- At every stage the generalized functions and sections form a Mathlib Lie–Rinehart algebra
over the generalized scalars. -/
example : LieRinehartAlgebra (T ⟶ R) (hA.Functions T) (hA.Sections T) := inferInstance

example (r : T ⟶ R) (a : hA.Functions T) :
    r • a = ((r ≫ i) * (show T ⟶ A from a) : T ⟶ A) :=
  hA.functions_smul T r a

example (r : T ⟶ R) (x : hA.Sections T) :
    r • x = ((r ≫ i) • (show T ⟶ L from x) : T ⟶ L) :=
  hA.sections_smul T r x

example (r : T ⟶ R) (a : hA.Functions T) (x : hA.Sections T) : (r • a) • x = r • a • x :=
  smul_assoc r a x

/-- Mathlib's Lie module and Lie algebra laws over the generalized scalars at every stage. -/
example (r : T ⟶ R) (x : hA.Sections T) (a : hA.Functions T) : ⁅r • x, a⁆ = r • ⁅x, a⁆ :=
  smul_lie r x a

example (r : T ⟶ R) (x y : hA.Sections T) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := lie_smul r x y

variable {T}

example (x y : T ⟶ L) (r : T ⟶ R) :
    lift x ((r ≫ i) • y) ≫ bracket = (r ≫ i) • (lift x y ≫ bracket) :=
  hA.lie_algebraMap_smul x y r

example (x y : T ⟶ L) (r : T ⟶ R) :
    lift ((r ≫ i) • x) y ≫ bracket = (r ≫ i) • (lift x y ≫ bracket) :=
  hA.algebraMap_smul_lie x y r

example (x : T ⟶ L) (r : T ⟶ R) (a : T ⟶ A) :
    lift x ((r ≫ i) * a) ≫ anchor = (r ≫ i) * (lift x a ≫ anchor) :=
  hA.anchor_algebraMap_mul x r a

example : LieRinehartEquations L bracket anchor ∧
    lift (fst L R) (snd L R ≫ i) ≫ anchor = 0 :=
  (isLieRinehartAlgebra_iff i L bracket anchor).1 hA

example (e : LieRinehartEquations L bracket anchor)
    (h0 : lift (fst L R) (snd L R ≫ i) ≫ anchor = 0) :
    IsLieRinehartAlgebra i L bracket anchor :=
  (isLieRinehartAlgebra_iff i L bracket anchor).2 ⟨e, h0⟩

end Algebra

section Abelian

variable (i : R ⟶ A) [IsRingHom i] (L) (T : C)

/-- Every internal module carries the abelian Lie–Rinehart algebra structure. -/
example : IsLieRinehartAlgebra i L (0 : L ⊗ L ⟶ L) (0 : L ⊗ A ⟶ A) :=
  IsLieRinehartAlgebra.zero i L

/-- In the abelian structure the stage-wise bracket and action vanish. -/
example (x y : (IsLieRinehartAlgebra.zero i L).Sections T) : ⁅x, y⁆ = 0 :=
  AddMonObj.comp_zero _

example (x : (IsLieRinehartAlgebra.zero i L).Sections T)
    (a : (IsLieRinehartAlgebra.zero i L).Functions T) : ⁅x, a⁆ = 0 :=
  AddMonObj.comp_zero _

/-- Mathlib's anchor of the abelian structure is zero at every stage. -/
example (x : (IsLieRinehartAlgebra.zero i L).Sections T) :
    LieRinehartAlgebra.anchor (T ⟶ R) ((IsLieRinehartAlgebra.zero i L).Functions T)
      ((IsLieRinehartAlgebra.zero i L).Sections T) x = 0 := by
  ext a
  exact AddMonObj.comp_zero _

end Abelian

end LieRinehartTest
