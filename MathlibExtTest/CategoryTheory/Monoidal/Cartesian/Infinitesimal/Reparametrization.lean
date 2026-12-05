/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Reparametrization
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
Consumer checks for the reparametrizations of finite first-order infinitesimals, including
zero-padding and duplication into `D(3)`, the orientation of a three-cycle, composition of
scalar matrices, and a nonconstant scalar at a `Bool` parameter object.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace ReparametrizationTest

universe v u

section Chosen

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (1 + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R)) (higherInfinitesimalEquations 1 n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (1 + 1) → Fin n))]

open CategoryTheory.pairwiseInfinitesimals

example {T : C} (x : Fin n → (T ⟶ R)) (hx : ∀ i j, x i * x j = 0) (i : Fin n) :
    liftPairwise R n x hx ≫ higherInfinitesimalsTuple.coord R 1 n i = x i :=
  liftPairwise_coord R n x hx i

example {T : C} (x : T ⟶ pairwiseInfinitesimals R n) :
    CartesianMonoidalCategory.lift (0 : T ⟶ R) x ≫ scale R n = toUnit T ≫ basePoint R n :=
  scale_zero R n x

example {T : C} (r : T ⟶ R) (x : T ⟶ pairwiseInfinitesimals R n) (i : Fin n) :
    CartesianMonoidalCategory.lift r x ≫ scale R n ≫ higherInfinitesimalsTuple.coord R 1 n i =
      r * (x ≫ higherInfinitesimalsTuple.coord R 1 n i) := lift_scale_coord R n r x i

example {T : C} (r s : T ⟶ R) (x : T ⟶ pairwiseInfinitesimals R n) :
    CartesianMonoidalCategory.lift r (CartesianMonoidalCategory.lift s x ≫ scale R n) ≫
      scale R n = CartesianMonoidalCategory.lift (r * s) x ≫ scale R n := scale_scale R n r s x

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

example (i : Fin n) : axis R n i ≫ fold R n = 𝟙 _ := axis_fold R n i

example (i j : Fin n) (h : j ≠ i) :
    axis R n i ≫ project R n j = toUnit _ ≫ firstOrderInfinitesimals.zero R :=
  axis_project_of_ne R n i j h

end Chosen

section Finite

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasFiniteProducts C] [HasEqualizers C]

open CategoryTheory.pairwiseInfinitesimals

private abbrev padFirstTwo : Fin 3 → Option (Fin 2) := ![some 0, some 1, none]
private abbrev doubleFirst : Fin 3 → Option (Fin 2) := ![some 0, some 0, some 1]

example : basePoint R 2 ≫ select R 2 3 padFirstTwo = basePoint R 3 :=
  basePoint_select R 2 3 padFirstTwo

example : axis R 2 0 ≫ select R 2 3 padFirstTwo = axis R 3 0 := by
  apply higherInfinitesimalsTuple.hom_ext R 1 3
  intro i
  fin_cases i <;> simp [AddMonObj.comp_zero]

example : axis R 2 1 ≫ select R 2 3 padFirstTwo = axis R 3 1 := by
  apply higherInfinitesimalsTuple.hom_ext R 1 3
  intro i
  fin_cases i <;> simp [AddMonObj.comp_zero]

example : axis R 2 0 ≫ select R 2 3 doubleFirst = diagonal R 2 ≫ select R 2 3 padFirstTwo := by
  apply higherInfinitesimalsTuple.hom_ext R 1 3
  intro i
  fin_cases i <;> simp [AddMonObj.comp_zero]

example : axis R 2 1 ≫ select R 2 3 doubleFirst = axis R 3 2 := by
  apply higherInfinitesimalsTuple.hom_ext R 1 3
  intro i
  fin_cases i <;> simp

example : diagonal R 2 ≫ select R 2 3 doubleFirst = diagonal R 3 := by
  apply higherInfinitesimalsTuple.hom_ext R 1 3
  intro i
  fin_cases i <;> simp

private def cycle : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

example : permute R 3 cycle ≫ higherInfinitesimalsTuple.coord R 1 3 0 =
    higherInfinitesimalsTuple.coord R 1 3 1 := by
  rw [permute_coord, show cycle.symm 0 = 1 by decide]

example : axis R 3 0 ≫ permute R 3 cycle = axis R 3 2 := by
  rw [axis_permute, show cycle 0 = 2 by decide]

example : permute R 3 cycle ≫ fold R 3 = fold R 3 := permute_fold R 3 cycle

example {T : C} (b : Fin 1 → Fin 2 → (T ⟶ R)) (a : Fin 2 → Fin 3 → (T ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R 3) :
    reparametrize R 2 1 b (reparametrize R 3 2 a x) ≫ higherInfinitesimalsTuple.coord R 1 1 0 =
      ∑ i, (∑ j, b 0 j * a j i) * (x ≫ higherInfinitesimalsTuple.coord R 1 3 i) := by
  rw [reparametrize_reparametrize R 3 2 1, reparametrize_coord]

example {S T : C} (q : T ⟶ S) (a : Fin 2 → Fin 3 → (S ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R 3) :
    CartesianMonoidalCategory.lift q x ≫ parameterMap R 3 2 S a ≫
      higherInfinitesimalsTuple.coord R 1 2 1 =
        ∑ i, (q ≫ a 1 i) * (x ≫ higherInfinitesimalsTuple.coord R 1 3 i) :=
  lift_parameterMap_coord R 3 2 q a x 1

example {T : C} (x : T ⟶ pairwiseInfinitesimals R 3) :
    reparametrize R 3 2 (fun _ _ ↦ 0) x = toUnit T ≫ basePoint R 2 :=
  reparametrize_zero R 3 2 x

example {S T : C} (q : S ⟶ T) (a : Fin 2 → Fin 3 → (T ⟶ R))
    (x : T ⟶ pairwiseInfinitesimals R 3) :
    q ≫ reparametrize R 3 2 a x = reparametrize R 3 2 (fun j i ↦ q ≫ a j i) (q ≫ x) :=
  comp_reparametrize R 3 2 q a x

end Finite

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

open CategoryTheory.pairwiseInfinitesimals

private def two : Bool ⟶ ZMod 4 := ↾fun _ ↦ 2
private def parameter : Bool ⟶ ZMod 4 := ↾fun b ↦ if b then 3 else 2

private theorem two_sq : two * two = 0 :=
  ConcreteCategory.hom_ext _ _ (fun _ ↦ by
    change (2 : ZMod 4) * 2 = 0
    decide)

private def input : Bool ⟶ pairwiseInfinitesimals (ZMod 4) 2 :=
  firstOrderInfinitesimals.lift two two_sq ≫ axis (ZMod 4) 2 1

/-- Scaling the second coordinate `2` by `3` preserves it and scaling by `2` kills it. -/
example (b : Bool) :
    (CartesianMonoidalCategory.lift parameter input ≫ scale (ZMod 4) 2 ≫
      higherInfinitesimalsTuple.coord (ZMod 4) 1 2 1) b = if b then 2 else 0 := by
  rw [lift_scale_coord]
  have hcoord : input ≫ higherInfinitesimalsTuple.coord (ZMod 4) 1 2 1 = two := by
    simp [input]
  rw [hcoord]
  cases b <;> decide

end Types

end ReparametrizationTest
