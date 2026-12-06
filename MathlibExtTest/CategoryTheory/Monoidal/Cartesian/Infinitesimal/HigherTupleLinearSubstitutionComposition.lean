/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearSubstitutionComposition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two shears on an order-two tuple over `ZMod 27` give different tuples in opposite orders.
The forward order retains a nonzero mixed quadratic word; the reverse order kills it.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open CartesianMonoidalCategory (fst)
open scoped RingObj CommRingObj

namespace HigherTupleLinearSubstitutionCompositionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev ScalarMatrix := Matrix (Fin 2) (Fin 2) R
private abbrev StageMatrix := Matrix (Fin 2) (Fin 2) (T ⟶ R)

private def upper : ScalarMatrix := fun i j ↦ if i = j ∨ i = 0 then 1 else 0
private def lower : ScalarMatrix := fun i j ↦ if i = j then 1 else if i = 1 then 2 else 0
private def a : StageMatrix := fun i j ↦ ↾fun _ ↦ upper i j
private def b : StageMatrix := fun i j ↦ ↾fun _ ↦ lower i j

private def inputValue (i : Fin 2) : R := if i = 0 then 3 else 21
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ inputValue i

private theorem inputWords (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ i j k : Fin 2, inputValue i * inputValue j * inputValue k = 0)
    (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry inputWords

private def evaluation : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := evaluation (x ≫ coord R 2 2 i)

private theorem read_input : read input = inputValue := by
  funext i
  exact congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 entry inputWords i)

private def act (matrix : StageMatrix) (x : T ⟶ D) : T ⟶ D :=
  CartesianMonoidalCategory.lift (𝟙 T) x ≫ linearSubstitutionMap R 2 T matrix

private theorem read_act (matrix : StageMatrix) (x : T ⟶ D) :
    read (act matrix x) = (matrix.map evaluation).mulVec (read x) := by
  funext i
  have h := congrArg evaluation (lift_linearSubstitutionMap_coord R 2 (𝟙 T) matrix x i)
  simpa only [read, act, Category.assoc, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
    map_sum, map_mul, Category.id_comp] using h

private def step (first second : StageMatrix) : T ⟶ D :=
  CartesianMonoidalCategory.lift (𝟙 T) input ≫
    CartesianMonoidalCategory.lift (fst T D) (linearSubstitutionMap R 2 T first) ≫
      linearSubstitutionMap R 2 T second

private theorem step_as_act (first second : StageMatrix) :
    step first second = act second (act first input) := by
  unfold step act
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst]

private abbrev forward := step a b
private abbrev productPath := act (b * a) input
private abbrev reverse := step b a

example : forward = productPath := by
  unfold forward productPath step act
  rw [linearSubstitutionMap_comp R 2 T a b]

example : linearSubstitution R 2 b (linearSubstitution R 2 a input) =
    linearSubstitution R 2 (b * a) input := linearSubstitution_comp R 2 a b input

example : linearSubstitution R 2 (1 : StageMatrix) input = input := linearSubstitution_one R 2 input

private theorem a_eval : a.map evaluation = upper := rfl
private theorem b_eval : b.map evaluation = lower := rfl

example : b * a ≠ a * b := by
  intro h
  have h' := congrArg (fun matrix : StageMatrix ↦ matrix.map evaluation 0 0) h
  rw [Matrix.map_mul, Matrix.map_mul, a_eval, b_eval] at h'
  exact (by decide : (lower * upper) 0 0 ≠ (upper * lower) 0 0) h'

private theorem forward_values : (read forward 0, read forward 1) = (24, 15) := by
  rw [forward, step_as_act, read_act, read_act, read_input, a_eval, b_eval]
  decide

private theorem product_values : (read productPath 0, read productPath 1) = (24, 15) := by
  rw [productPath, read_act, Matrix.map_mul, read_input, a_eval, b_eval]
  decide

private theorem reverse_values : (read reverse 0, read reverse 1) = (3, 0) := by
  rw [reverse, step_as_act, read_act, read_act, read_input, a_eval, b_eval]
  decide

example : read forward 0 ≠ read reverse 0 := by
  have hf : read forward 0 = 24 := congrArg Prod.fst forward_values
  have hr : read reverse 0 = 3 := congrArg Prod.fst reverse_values
  rw [hf, hr]
  decide

private theorem forward_word : read forward 0 * read forward 1 = 9 :=
  (congrArg (fun p : R × R ↦ p.1 * p.2) forward_values).trans (by decide)

private theorem product_word : read productPath 0 * read productPath 1 = 9 :=
  (congrArg (fun p : R × R ↦ p.1 * p.2) product_values).trans (by decide)

example : read forward 0 * read forward 1 = 9 ∧ read productPath 0 * read productPath 1 = 9 :=
  ⟨forward_word, product_word⟩

example : read forward 0 * read forward 1 ≠ read reverse 0 * read reverse 1 := by
  have hr : read reverse 0 * read reverse 1 = 0 :=
    (congrArg (fun p : R × R ↦ p.1 * p.2) reverse_values).trans (by decide)
  rw [forward_word, hr]
  decide

end HigherTupleLinearSubstitutionCompositionTest
