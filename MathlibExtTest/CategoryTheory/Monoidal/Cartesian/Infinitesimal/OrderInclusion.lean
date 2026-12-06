/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
Consumer checks for the coordinate-preserving order inclusions. In `ZMod 8`, the point `2` and
the tuple `(2, 6)` have order two but not order one. The target equations are tested on a word
with both repetitions and mixed indices, and arity zero is also allowed.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace OrderInclusionTest

universe v u

section AbstractScalar

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [RingObj R] {k l m : ℕ}
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (k + 1)) (0 : R ⟶ R)]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (l + 1)) (0 : R ⟶ R)]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (m + 1)) (0 : R ⟶ R)]

open CategoryTheory.higherInfinitesimals

example (h : k ≤ l) : Mono (orderInclusion R h) := inferInstance

example : orderInclusion R (le_refl k) = 𝟙 (higherInfinitesimals R k) := by simp

example (hkl : k ≤ l) (hlm : l ≤ m) :
    orderInclusion R hkl ≫ orderInclusion R hlm = orderInclusion R (hkl.trans hlm) := by simp

end AbstractScalar

section AbstractTuple

open CartesianMonoidalCategory (toUnit)
open CategoryTheory.higherInfinitesimalsTuple

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (n : ℕ) {k l : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasProduct (fun _ : Fin (l + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R)) (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R)) (higherInfinitesimalEquations l n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (l + 1) → Fin n))]

example {T : C} (p : T ⟶ higherInfinitesimalsTuple R k n) (h : k ≤ l) (i : Fin n) :
    (p ≫ orderInclusion R n h) ≫ coord R l n i = p ≫ coord R k n i := by simp

end AbstractTuple

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 8
private abbrev Scalar (k : ℕ) := higherInfinitesimals A k
private abbrev Tuple (k n : ℕ) := higherInfinitesimalsTuple A k n

private def two : 𝟙_ Type ⟶ A := ↾fun _ ↦ 2

private theorem two_cube : two ^ 3 = 0 :=
  ConcreteCategory.hom_ext _ _ (fun _ ↦ by
    change (2 : A) ^ 3 = 0
    decide)

private def orderTwo : 𝟙_ Type ⟶ Scalar 2 := higherInfinitesimals.lift A 2 two two_cube

example : ((orderTwo ≫ higherInfinitesimals.orderInclusion A (show 2 ≤ 3 by decide)) ≫
    higherInfinitesimals.ι A 3) PUnit.unit = 2 := by
  simp [orderTwo, two]

/-- The order-two scalar point `2` is not in the image of the inclusion from order one. -/
private theorem orderTwo_not_in_image : ¬ ∃ p : 𝟙_ Type ⟶ Scalar 1,
    p ≫ higherInfinitesimals.orderInclusion A (show 1 ≤ 2 by decide) = orderTwo := by
  rintro ⟨p, hp⟩
  have hcoord : p ≫ higherInfinitesimals.ι A 1 = two := by
    simpa only [Category.assoc, higherInfinitesimals.orderInclusion_ι, orderTwo,
      higherInfinitesimals.lift_ι] using hp =≫ higherInfinitesimals.ι A 2
  have h := higherInfinitesimals.comp_ι_pow A 1 p
  rw [hcoord] at h
  have heval := ConcreteCategory.congr_hom h PUnit.unit
  change (2 : A) ^ 2 = 0 at heval
  exact (by decide : (2 : A) ^ 2 ≠ 0) heval

private def input (i : Fin 2) : 𝟙_ Type ⟶ A := ↾fun _ ↦ if i = 0 then 2 else 6

private theorem input_cubic (word : Fin (2 + 1) → Fin 2) : (∏ j, input (word j)) = 0 := by
  have h (i j k : Fin 2) : input i * input j * input k = 0 := by
    refine ConcreteCategory.hom_ext _ _ (fun _ ↦ ?_)
    change (if i = 0 then (2 : A) else 6) * (if j = 0 then 2 else 6) *
      (if k = 0 then 2 else 6) = 0
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  change (∏ j : Fin 3, input (word j)) = 0
  simpa only [Fin.prod_univ_three] using h (word 0) (word 1) (word 2)

private def tupleTwo : 𝟙_ Type ⟶ Tuple 2 2 := higherInfinitesimalsTuple.lift A 2 2 input input_cubic

private def tupleThree : 𝟙_ Type ⟶ Tuple 3 2 :=
  tupleTwo ≫ higherInfinitesimalsTuple.orderInclusion A 2 (show 2 ≤ 3 by decide)

example : (tupleThree ≫ higherInfinitesimalsTuple.coord A 3 2 0) PUnit.unit = 2 := by
  simp [tupleThree, tupleTwo, input]

example : (tupleThree ≫ higherInfinitesimalsTuple.coord A 3 2 1) PUnit.unit = 6 := by
  simp [tupleThree, tupleTwo, input]

/-- The order-three equation for the word `(0, 1, 0, 1)` vanishes on the included tuple,
although the product of its first two coordinates is nonzero. -/
example : (∏ j : Fin 4, tupleThree ≫ higherInfinitesimalsTuple.coord A 3 2 (![0, 1, 0, 1] j)) = 0 :=
  higherInfinitesimalsTuple.prod_coord A 3 2 tupleThree ![0, 1, 0, 1]

/-- The mixed degree-two product `2 * 6` rules out lifting the tuple through order one. -/
private theorem tupleTwo_not_in_image : ¬ ∃ p : 𝟙_ Type ⟶ Tuple 1 2,
    p ≫ higherInfinitesimalsTuple.orderInclusion A 2 (show 1 ≤ 2 by decide) = tupleTwo := by
  rintro ⟨p, hp⟩
  have hcoord (i : Fin 2) : p ≫ higherInfinitesimalsTuple.coord A 1 2 i = input i := by
    simpa only [Category.assoc, higherInfinitesimalsTuple.orderInclusion_coord, tupleTwo,
      higherInfinitesimalsTuple.lift_coord] using hp =≫ higherInfinitesimalsTuple.coord A 2 2 i
  have h := higherInfinitesimalsTuple.prod_coord A 1 2 p ![0, 1]
  change (∏ j : Fin 2, p ≫ higherInfinitesimalsTuple.coord A 1 2 (![0, 1] j)) = 0 at h
  rw [Fin.prod_univ_two] at h
  change (p ≫ higherInfinitesimalsTuple.coord A 1 2 0) *
    (p ≫ higherInfinitesimalsTuple.coord A 1 2 1) = 0 at h
  simp only [hcoord] at h
  have heval := ConcreteCategory.congr_hom h PUnit.unit
  change (2 : A) * 6 = 0 at heval
  exact (by decide : (2 : A) * 6 ≠ 0) heval

/-- In `Type`, the order-one to order-two scalar inclusion for `ZMod 8` is not epi. -/
theorem scalar_orderInclusion_not_epi :
    ¬ Epi (higherInfinitesimals.orderInclusion (ZMod 8) (show 1 ≤ 2 by decide)) := by
  intro hepi
  obtain ⟨p, hp⟩ := (epi_iff_surjective _).mp hepi (orderTwo PUnit.unit)
  apply orderTwo_not_in_image
  refine ⟨↾fun _ ↦ p, ConcreteCategory.hom_ext _ _ (fun t ↦ ?_)⟩
  cases t
  exact hp

/-- In `Type`, the order-one to order-two tuple inclusion for `ZMod 8` is not epi. -/
theorem tuple_orderInclusion_not_epi :
    ¬ Epi (higherInfinitesimalsTuple.orderInclusion (ZMod 8) 2 (show 1 ≤ 2 by decide)) := by
  intro hepi
  obtain ⟨p, hp⟩ := (epi_iff_surjective _).mp hepi (tupleTwo PUnit.unit)
  apply tupleTwo_not_in_image
  refine ⟨↾fun _ ↦ p, ConcreteCategory.hom_ext _ _ (fun t ↦ ?_)⟩
  cases t
  exact hp

open CategoryTheory.higherInfinitesimalsTuple

example : Mono (orderInclusion A 2 (show 2 ≤ 3 by decide)) := inferInstance

example : orderInclusion A 2 (le_refl 2) = 𝟙 (Tuple 2 2) := by simp

example : orderInclusion A 2 (show 1 ≤ 2 by decide) ≫ orderInclusion A 2 (show 2 ≤ 3 by decide) =
    orderInclusion A 2 (show 1 ≤ 3 by decide) := by simp

example : orderInclusion A 1 (show 2 ≤ 3 by decide) ≫ (arityOneIso A 3).hom =
    (arityOneIso A 2).hom ≫ higherInfinitesimals.orderInclusion A (show 2 ≤ 3 by decide) :=
  orderInclusion_arityOneIso_hom A (by decide : 2 ≤ 3)

example : IsIso (orderInclusion A 0 (show 2 ≤ 3 by decide)) := by
  let e : Tuple 2 0 ≅ Tuple 3 0 :=
    { hom := orderInclusion A 0 (show 2 ≤ 3 by decide)
      inv := lift A 2 0 (fun i ↦ i.elim0) (fun word ↦ (word 0).elim0)
      hom_inv_id := hom_ext A 2 0 (fun i ↦ i.elim0)
      inv_hom_id := hom_ext A 3 0 (fun i ↦ i.elim0) }
  exact e.isIso_hom

end Types

end OrderInclusionTest
