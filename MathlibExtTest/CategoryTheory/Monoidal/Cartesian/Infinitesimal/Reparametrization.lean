/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Reparametrization
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.Algebra.BigOperators.Fin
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

section StageVaryingMatrices

attribute [local instance] PointwiseRingTest.typeCommRingObj

open CategoryTheory.pairwiseInfinitesimals

private abbrev K := ZMod 49
private abbrev D₂ := pairwiseInfinitesimals K 2
private abbrev Coefficients (T : Type) := Fin 2 → Fin 2 → (T ⟶ K)

private def column (t : Bool) : Fin 2 → K := if t then ![21, 35] else ![7, 14]
private def coordinate (i : Fin 2) : Bool ⟶ K := ↾fun t ↦ column t i

private theorem words (a : Fin (1 + 1) → Fin 2) : (∏ k, coordinate (a k)) = 0 := by
  rw [Fin.prod_univ_two]
  generalize a 0 = i
  generalize a 1 = j
  apply ConcreteCategory.hom_ext
  intro t
  change column t i * column t j = 0
  cases t <;> fin_cases i <;> fin_cases j <;> decide

private def tuple : Bool ⟶ D₂ := higherInfinitesimalsTuple.lift K 1 2 coordinate words

private def firstEntries (t : Bool) : Fin 2 → Fin 2 → K :=
  if t then ![![2, 0], ![4, 1]] else ![![1, 2], ![0, 1]]
private def secondEntries (t : Bool) : Fin 2 → Fin 2 → K :=
  if t then ![![1, 3], ![0, 2]] else ![![2, 0], ![3, 2]]

private def firstMatrix : Coefficients Bool := fun j i ↦ ↾fun t ↦ firstEntries t j i
private def secondMatrix : Coefficients Bool := fun j i ↦ ↾fun t ↦ secondEntries t j i

private def multiply {T : Type} (b a : Coefficients T) : Coefficients T :=
  fun j i ↦ ∑ k, b j k * a k i

private theorem multiply_read {T : Type} (b a : Coefficients T) (t : T) (j i : Fin 2) :
    (multiply b a j i) t = (b j 0) t * (a 0 i) t + (b j 1) t * (a 1 i) t := by
  rw [multiply, Fin.sum_univ_two]
  rfl

private def act {T : Type} (a : Coefficients T) (x : T ⟶ D₂) : T ⟶ D₂ :=
  CartesianMonoidalCategory.lift (𝟙 T) x ≫ parameterMap K 2 2 T a

private def readCoordinate {T : Type} (x : T ⟶ D₂) (t : T) (j : Fin 2) : K :=
  (x ≫ higherInfinitesimalsTuple.coord K 1 2 j) t

private theorem tuple_read (t : Bool) (j : Fin 2) : readCoordinate tuple t j = column t j := by
  rw [readCoordinate, tuple, higherInfinitesimalsTuple.lift_coord]
  rfl

private theorem act_read {T : Type} (a : Coefficients T) (x : T ⟶ D₂) (t : T) (j : Fin 2) :
    readCoordinate (act a x) t j =
      (a j 0) t * readCoordinate x t 0 + (a j 1) t * readCoordinate x t 1 := by
  rw [readCoordinate, act, Category.assoc, parameterMap, reparametrize, liftPairwise_coord,
    Fin.sum_univ_two]
  rfl

private abbrev successive := act secondMatrix (act firstMatrix tuple)
private abbrev together := act (multiply secondMatrix firstMatrix) tuple

private def intermediate (t : Bool) : Fin 2 → K := if t then ![42, 21] else ![35, 14]
private def expected (t : Bool) : Fin 2 → K := if t then ![7, 42] else ![21, 35]

/-- Both first-matrix coordinates respond to the Boolean stage. -/
example (t : Bool) (j : Fin 2) : readCoordinate (act firstMatrix tuple) t j = intermediate t j := by
  simp only [act_read, tuple_read]
  cases t <;> fin_cases j <;> decide

/-- Successive maps and the single composed matrix read the same independent numbers. -/
private theorem original_read (t : Bool) (j : Fin 2) :
    readCoordinate successive t j = expected t j ∧ readCoordinate together t j = expected t j := by
  constructor
  · simp only [act_read, tuple_read]
    cases t <;> fin_cases j <;> decide
  · simp only [act_read, tuple_read, multiply_read]
    cases t <;> fin_cases j <;> decide

private def restrict : Bool × Bool ⟶ Bool := ↾fun t ↦ if t.1 then !t.2 else t.2
private def pull (a : Coefficients Bool) : Coefficients (Bool × Bool) :=
  fun j i ↦ restrict ≫ a j i

private abbrev restrictedTuple := restrict ≫ tuple
private abbrev afterRestriction := act (pull secondMatrix) (act (pull firstMatrix) restrictedTuple)
private abbrev composedAfterRestriction := act (multiply (pull secondMatrix) (pull firstMatrix))
  restrictedTuple

private theorem restricted_tuple_read (t : Bool × Bool) (j : Fin 2) :
    readCoordinate restrictedTuple t j = column (restrict t) j := tuple_read (restrict t) j

/-- At the second stage, independently compute both routes with the restricted coefficients
and original restricted infinitesimal coordinates. -/
private theorem restricted_read (t : Bool × Bool) (j : Fin 2) :
    readCoordinate afterRestriction t j = expected (restrict t) j ∧
    readCoordinate composedAfterRestriction t j = expected (restrict t) j := by
  constructor
  · simp only [act_read, restricted_tuple_read, pull]
    obtain ⟨a, b⟩ := t
    cases a <;> cases b <;> fin_cases j <;> decide
  · simp only [act_read, restricted_tuple_read, multiply_read, pull]
    obtain ⟨a, b⟩ := t
    cases a <;> cases b <;> fin_cases j <;> decide

/-- Restricting the actual output tuple has the same coordinates as either calculation
at the smaller stage. -/
example (t : Bool × Bool) (j : Fin 2) :
    readCoordinate (restrict ≫ successive) t j = readCoordinate afterRestriction t j ∧
    readCoordinate (restrict ≫ together) t j = readCoordinate composedAfterRestriction t j := by
  have h := original_read (restrict t) j
  have k := restricted_read t j
  exact ⟨h.1.trans k.1.symm, h.2.trans k.2.symm⟩

/-- Reversing the arrows and transposing the product are detected on the original
coordinate, which reads `21` in the intended order. -/
example : readCoordinate (act firstMatrix (act secondMatrix tuple)) false 0 = 14 ∧
    readCoordinate (act (fun j i ↦ multiply secondMatrix firstMatrix i j) tuple) false 0 = 7 ∧
    readCoordinate successive false 0 = 21 := by
  refine ⟨?_, ?_, (original_read false 0).1⟩
  · simp only [act_read, tuple_read]
    decide
  · simp only [act_read, tuple_read, multiply_read]
    decide

end StageVaryingMatrices

end ReparametrizationTest
