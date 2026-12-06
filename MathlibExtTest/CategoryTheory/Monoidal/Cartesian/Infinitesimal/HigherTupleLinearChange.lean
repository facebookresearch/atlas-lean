/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
A shear on an order-two tuple depends on a Boolean parameter. Its inverse subtracts the
same parameter-dependent multiple, and both round trips retain the parameter and tuple.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open CartesianMonoidalCategory (fst snd)
open scoped CommRingObj RingObj

namespace HigherTupleLinearChangeTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev S := (Bool : Type)
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev M := Matrix (Fin 2) (Fin 2) (S ⟶ R)

private def shearParameter : S ⟶ R := ↾fun b ↦ if b then 2 else 0

private def shear : Mˣ where
  val := Matrix.transvection 0 1 shearParameter
  inv := Matrix.transvection 0 1 (-shearParameter)
  val_inv := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), neg_add_cancel,
    Matrix.transvection_zero]

private abbrev changeIso := linearChangeIso R 2 2 S shear

private def value (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i

private theorem words (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ a b c : Fin 2, value a * value b * value c = 0)
    (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry words

private def sample (b : Bool) : T ⟶ S ⊗ D := CartesianMonoidalCategory.lift (↾fun _ ↦ b) input

private def evaluation : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def stage (q : T ⟶ S ⊗ D) : Bool := (q ≫ fst S D) PUnit.unit
private def read (q : T ⟶ S ⊗ D) (i : Fin 2) : R := evaluation (q ≫ snd S D ≫ coord R 2 2 i)

private theorem sample_stage (b : Bool) : stage (sample b) = b := by
  simp only [stage, sample, CartesianMonoidalCategory.lift_fst]
  rfl

private theorem sample_read (b : Bool) : read (sample b) = value := by
  funext i
  simp only [read, sample, CartesianMonoidalCategory.lift_snd_assoc]
  exact congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 entry words i)

private theorem hom_stage (q : T ⟶ S ⊗ D) : stage (q ≫ changeIso.hom) = stage q := by
  have h := linearChangeIso_hom_fst R 2 2 S shear
  exact ConcreteCategory.congr_hom (congrArg (q ≫ ·) h) PUnit.unit

private theorem inv_stage (q : T ⟶ S ⊗ D) : stage (q ≫ changeIso.inv) = stage q := by
  have h := linearChangeIso_inv_fst R 2 2 S shear
  exact ConcreteCategory.congr_hom (congrArg (q ≫ ·) h) PUnit.unit

private def evalAt (b : Bool) : (S ⟶ R) →+* R where
  toFun f := f b
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem read_hom (q : T ⟶ S ⊗ D) :
    read (q ≫ changeIso.hom) = (shear.val.map (evalAt (stage q))).mulVec (read q) := by
  funext i
  have h' := linearChangeIso_hom_coord R 2 2 S shear i
  have hq := congrArg (fun f : S ⊗ D ⟶ R ↦ evaluation (q ≫ f)) h'
  have hparam (f : S ⟶ R) : evaluation (q ≫ fst S D ≫ f) = evalAt (stage q) f := rfl
  simpa only [read, Category.assoc, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
    MonObj.comp_mul, map_sum, map_mul, hparam, show
      q ≫ (∑ j, (fst S D ≫ shear.val i j) * (snd S D ≫ coord R 2 2 j)) =
        ∑ j, q ≫ ((fst S D ≫ shear.val i j) * (snd S D ≫ coord R 2 2 j)) from
      map_sum ((yonedaCommRingObj R).map q.op).hom _ _] using hq

private theorem read_inv (q : T ⟶ S ⊗ D) :
    read (q ≫ changeIso.inv) = (shear.inv.map (evalAt (stage q))).mulVec (read q) := by
  funext i
  have h := linearChangeIso_inv_coord R 2 2 S shear i
  have hq := congrArg (fun f : S ⊗ D ⟶ R ↦ evaluation (q ≫ f)) h
  have hparam (f : S ⟶ R) : evaluation (q ≫ fst S D ≫ f) = evalAt (stage q) f := rfl
  simpa only [read, Category.assoc, Matrix.mulVec_apply_eq_sum, Matrix.map_apply,
    MonObj.comp_mul, map_sum, map_mul, hparam, show
      q ≫ (∑ j, (fst S D ≫ shear.inv i j) * (snd S D ≫ coord R 2 2 j)) =
        ∑ j, q ≫ ((fst S D ≫ shear.inv i j) * (snd S D ≫ coord R 2 2 j)) from
      map_sum ((yonedaCommRingObj R).map q.op).hom _ _] using hq

example (b : Bool) :
    (read (sample b ≫ changeIso.hom) 0, read (sample b ≫ changeIso.hom) 1) =
      if b then (15, 6) else (3, 6) := by
  rw [read_hom, sample_stage, sample_read]
  cases b <;> decide

example (b : Bool) :
    (read (sample b ≫ changeIso.inv) 0, read (sample b ≫ changeIso.inv) 1) =
      if b then (18, 6) else (3, 6) := by
  rw [read_inv, sample_stage, sample_read]
  cases b <;> decide

example (b : Bool) : stage ((sample b ≫ changeIso.hom) ≫ changeIso.inv) = b ∧
    (read ((sample b ≫ changeIso.hom) ≫ changeIso.inv) 0,
      read ((sample b ≫ changeIso.hom) ≫ changeIso.inv) 1) = (3, 6) := by
  constructor
  · rw [inv_stage, hom_stage, sample_stage]
  · rw [read_inv, read_hom, hom_stage, sample_stage, sample_read]
    cases b <;> decide

example (b : Bool) : stage ((sample b ≫ changeIso.inv) ≫ changeIso.hom) = b ∧
    (read ((sample b ≫ changeIso.inv) ≫ changeIso.hom) 0,
      read ((sample b ≫ changeIso.inv) ≫ changeIso.hom) 1) = (3, 6) := by
  constructor
  · rw [hom_stage, inv_stage, sample_stage]
  · rw [read_hom, read_inv, inv_stage, sample_stage, sample_read]
    cases b <;> decide

end HigherTupleLinearChangeTest
