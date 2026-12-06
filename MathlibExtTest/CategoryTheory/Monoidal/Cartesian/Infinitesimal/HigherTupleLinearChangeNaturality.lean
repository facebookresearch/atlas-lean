/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleLinearChangeNaturality
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
The restriction from `Fin 3` to `Bool` pulls back two different nonzero shear coefficients.
Both directions of the change of coordinates can be read before or after changing parameter.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open CartesianMonoidalCategory (fst snd)
open scoped RingObj CommRingObj

namespace HigherTupleLinearChangeNaturalityTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev P := (Fin 3 : Type)
private abbrev S := (Bool : Type)
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev M (A : Type) := Matrix (Fin 2) (Fin 2) (A ⟶ R)

private def restriction : P ⟶ S := ↾fun i ↦ decide (i = 0)
private abbrev baseChange : P ⊗ D ⟶ S ⊗ D := restriction ⊗ₘ 𝟙 D
private def coefficient : S ⟶ R := ↾fun b ↦ if b then 2 else 1

private def shear : (M S)ˣ where
  val := Matrix.transvection 0 1 coefficient
  inv := Matrix.transvection 0 1 (-coefficient)
  val_inv := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), neg_add_cancel,
    Matrix.transvection_zero]

private abbrev pulled : (M P)ˣ :=
  Units.map (((yonedaCommRingObj R).map (op restriction)).hom.mapMatrix).toMonoidHom shear

private abbrev sourceIso := linearChangeIso R 2 2 P pulled
private abbrev targetIso := linearChangeIso R 2 2 S shear

example : IsPullback sourceIso.hom baseChange baseChange targetIso.hom :=
  linearChangeIso_hom_isPullback R 2 2 restriction shear

example : IsPullback sourceIso.inv baseChange baseChange targetIso.inv :=
  linearChangeIso_inv_isPullback R 2 2 restriction shear

private def value (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i
private theorem words (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ i j k : Fin 2, value i * value j * value k = 0) (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry words
private def sample (i : P) : T ⟶ P ⊗ D := CartesianMonoidalCategory.lift (↾fun _ ↦ i) input

private def evalAt {A : Type} (x : A) : (A ⟶ R) →+* R where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def parameter {A : Type} (q : T ⟶ A ⊗ D) : A := (q ≫ fst A D) PUnit.unit
private def read {A : Type} (q : T ⟶ A ⊗ D) (i : Fin 2) : R :=
  evalAt PUnit.unit (q ≫ snd A D ≫ coord R 2 2 i)

private theorem sample_parameter (i : P) : parameter (sample i) = i := by
  simp only [parameter, sample, CartesianMonoidalCategory.lift_fst]
  rfl

private theorem sample_read (i : P) : read (sample i) = value := by
  funext j
  simp only [read, sample, CartesianMonoidalCategory.lift_snd_assoc]
  exact congrArg (evalAt PUnit.unit) (higherInfinitesimalsTuple.lift_coord R 2 2 entry words j)

private theorem base_read (q : T ⟶ P ⊗ D) : read (q ≫ baseChange) = read q := by
  funext j
  simp only [read, baseChange, Category.assoc, CartesianMonoidalCategory.tensorHom_snd_assoc,
    Category.id_comp]

private theorem base_parameter (q : T ⟶ P ⊗ D) :
    parameter (q ≫ baseChange) = restriction (parameter q) := by
  simp only [parameter, baseChange, Category.assoc]
  rfl

private theorem read_subst {A : Type} (q : T ⟶ A ⊗ D) (e : A ⊗ D ⟶ A ⊗ D) (matrix : M A)
    (h : e ≫ snd A D = linearSubstitutionMap R 2 A (fun j i ↦ matrix j i)) :
    read (q ≫ e) = (matrix.map (evalAt (parameter q))).mulVec (read q) := by
  funext j
  have hc := lift_linearSubstitutionMap_coord R 2 (q ≫ fst A D)
    (fun j i ↦ matrix j i) (q ≫ snd A D) j
  rw [CartesianMonoidalCategory.lift_comp_fst_snd] at hc
  have he := congrArg (evalAt PUnit.unit) hc
  have hp (f : A ⟶ R) : evalAt PUnit.unit (q ≫ fst A D ≫ f) = evalAt (parameter q) f := rfl
  unfold read
  rw [Category.assoc, reassoc_of% h]
  simpa only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul, hp,
    Category.assoc] using he

private abbrev homLeft (i : P) := (sample i ≫ sourceIso.hom) ≫ baseChange
private abbrev homRight (i : P) := (sample i ≫ baseChange) ≫ targetIso.hom
private abbrev invLeft (i : P) := (sample i ≫ sourceIso.inv) ≫ baseChange
private abbrev invRight (i : P) := (sample i ≫ baseChange) ≫ targetIso.inv

example (i : P) : homLeft i = homRight i := by
  unfold homLeft homRight
  simp only [Category.assoc, linearChangeIso_hom_natural R 2 2 restriction shear]

example (i : P) : invLeft i = invRight i := by
  unfold invLeft invRight
  simp only [Category.assoc, linearChangeIso_inv_natural R 2 2 restriction shear]

private def coordinates (q : T ⟶ S ⊗ D) : R × R := (read q 0, read q 1)

example : (coordinates (homLeft 0), coordinates (homLeft 1)) = ((15, 6), (9, 6)) := by
  simp only [coordinates, homLeft, base_read,
    read_subst _ _ pulled.val (linearChangeIso_hom_snd R 2 2 P pulled),
    sample_read, sample_parameter]
  decide

example : (coordinates (homRight 0), coordinates (homRight 1)) = ((15, 6), (9, 6)) := by
  simp only [coordinates, homRight,
    read_subst _ _ shear.val (linearChangeIso_hom_snd R 2 2 S shear),
    base_read, base_parameter, sample_read, sample_parameter]
  decide

example : (coordinates (invLeft 0), coordinates (invLeft 1)) = ((18, 6), (24, 6)) := by
  simp only [coordinates, invLeft, base_read,
    read_subst _ _ pulled.inv (linearChangeIso_inv_snd R 2 2 P pulled),
    sample_read, sample_parameter]
  decide

example : (coordinates (invRight 0), coordinates (invRight 1)) = ((18, 6), (24, 6)) := by
  simp only [coordinates, invRight,
    read_subst _ _ shear.inv (linearChangeIso_inv_snd R 2 2 S shear),
    base_read, base_parameter, sample_read, sample_parameter]
  decide

end HigherTupleLinearChangeNaturalityTest
