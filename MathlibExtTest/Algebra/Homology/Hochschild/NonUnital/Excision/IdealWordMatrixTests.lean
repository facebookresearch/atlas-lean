/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.IdealBlockFaces
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Excision.CoefficientIdealCountFaces
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Matrix ideal words and ordered Hochschild faces

In the product of two rational matrix rings, the first factor is a two-sided ideal. The word
(E01,E10) has two ideal entries. Its adjacent face gives E00, while its wrapping face gives
E11, detecting the order of the product. The actual tensor faces are distinct and nonzero.
The face lowers the required ideal count from two to one, including with the passive
coefficient five. Inserting the two ideal entries after a prefix retains the same ordered
product. The algebra's actual unit earns the two-column Hochschild comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace MathlibExtTest.HochschildExcisionIdealWords

private abbrev Q := Matrix (Fin 2) (Fin 2) ℚ
private abbrev A := Q × Q
private def I : NonUnitalSubalgebra ℚ A where
  carrier := {a | a.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.2 + b.2 = 0
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    rw [ha, hb, add_zero]
  mul_mem' {a b} _ha hb := by
    change a.2 * b.2 = 0
    change b.2 = 0 at hb
    rw [hb, mul_zero]
  smul_mem' r a ha := by
    change r • a.2 = 0
    change a.2 = 0 at ha
    rw [ha, smul_zero]

private instance : I.IsTwoSided where
  mul_mem_left a {x} hx := by
    change a.2 * x.2 = 0
    change x.2 = 0 at hx
    rw [hx, mul_zero]
  mul_mem_right {x} hx a := by
    change x.2 * a.2 = 0
    change x.2 = 0 at hx
    rw [hx, zero_mul]

private abbrev x : A := (Matrix.single 0 1 (1 : ℚ), 0)
private abbrev y : A := (Matrix.single 1 0 (1 : ℚ), 0)
private abbrev a : Fin 2 → A := Fin.cons x (fun _ : Fin 1 => y)
private abbrev oneFactor : TensorPower ℚ 1 A ≃ₗ[ℚ] A :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0
private def firstWord := regularWordFace ℚ A 0 (0 : Fin 2) (PiTensorProduct.tprod ℚ a)
private def lastWord := regularWordFace ℚ A 0 (Fin.last 1) (PiTensorProduct.tprod ℚ a)

private theorem count_two : idealEntryCount ℚ A I a = 2 := by
  classical
  have hm (i : Fin 2) : a i ∈ I.toSubmodule := by
    fin_cases i <;> rfl
  simp [idealEntryCount, hm]

private theorem first_coordinate : oneFactor firstWord = x * y := by
  have ha : hochschildMulAdjacent (0 : Fin 1) a = (fun _ : Fin 1 => x * y) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := regularWordFace_castSucc_tprod ℚ A 0 (0 : Fin 1) a
  rw [ha] at h
  exact (congrArg oneFactor h).trans
    (PiTensorProduct.subsingletonEquiv_apply_tprod 0 (fun _ : Fin 1 => x * y))

private theorem last_coordinate : oneFactor lastWord = y * x := by
  have ha : hochschildMulAdjacent (0 : Fin 1)
      (fun i => a ((finRotate 2).symm i)) = (fun _ : Fin 1 => y * x) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have h0 : (finRotate 2).symm (0 : Fin 2) = 1 := by decide
    have h1 : (finRotate 2).symm (1 : Fin 2) = 0 := by decide
    change a ((finRotate 2).symm 0) * a ((finRotate 2).symm 1) = y * x
    rw [h0, h1]
    rfl
  have h := regularWordFace_last_tprod ℚ A 0 a
  rw [ha] at h
  exact (congrArg oneFactor h).trans
    (PiTensorProduct.subsingletonEquiv_apply_tprod 0 (fun _ : Fin 1 => y * x))

private theorem first_value : (oneFactor firstWord).1 0 0 = 1 := by
  rw [first_coordinate]
  norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
private theorem last_value : (oneFactor lastWord).1 0 0 = 0 := by
  rw [last_coordinate]
  norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

example : idealEntryCount ℚ A I a = 2 := count_two
example : (oneFactor firstWord).1 0 0 = 1 := first_value
example : (oneFactor lastWord).1 0 0 = 0 := last_value
private theorem last_second_value : (oneFactor lastWord).1 1 1 = 1 := by
  rw [last_coordinate]
  norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
example : (oneFactor lastWord).1 1 1 = 1 := last_second_value

example : firstWord ≠ lastWord := by
  intro h
  have hv := congrArg (fun t => (oneFactor t).1 0 0) h
  rw [first_value, last_value] at hv
  norm_num at hv

example : firstWord ≠ 0 := by
  intro h
  have hc : oneFactor firstWord = 0 := (congrArg oneFactor h).trans oneFactor.map_zero
  have hv := congrArg (fun z : A => z.1 0 0) hc
  rw [first_value] at hv
  norm_num at hv

example : lastWord ≠ 0 := by
  intro h
  have hc : oneFactor lastWord = 0 := (congrArg oneFactor h).trans oneFactor.map_zero
  have hv := congrArg (fun z : A => z.1 1 1) hc
  rw [last_second_value] at hv
  norm_num at hv

private theorem word_mem : PiTensorProduct.tprod ℚ a ∈ idealWordSpan ℚ A I 2 2 := by
  apply Submodule.subset_span
  exact ⟨a, count_two.ge, rfl⟩

example : firstWord ∈ idealWordSpan ℚ A I 1 1 :=
  (idealWordSpan_regularWordFace ℚ A I 0 2 (0 : Fin 2))
    (Submodule.mem_map.mpr ⟨PiTensorProduct.tprod ℚ a, word_mem, rfl⟩)

private def coefficientWord := (5 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ a
private theorem coefficient_mem : coefficientWord ∈ coefficientIdealWordSpan ℚ A I ℚ 2 2 := by
  apply Submodule.subset_span
  exact ⟨(5 : ℚ), a, count_two.ge, rfl⟩

example : TensorProduct.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (regularWordFace ℚ A 0 0)
    coefficientWord ∈ coefficientIdealWordSpan ℚ A I ℚ 1 1 :=
  (coefficientIdealWordSpan_regularWordFace ℚ A I ℚ 0 2 (0 : Fin 1))
    (Submodule.mem_map.mpr ⟨coefficientWord, coefficient_mem, rfl⟩)

private abbrev xI : I.Algebra := ⟨x, rfl⟩
private abbrev yI : I.Algebra := ⟨y, rfl⟩
private abbrev prefix : Fin 1 → A := fun _ => 1
private abbrev block : Fin 2 → I.Algebra := Fin.cons xI (fun _ : Fin 1 => yI)
private abbrev suffix : Fin 0 → A := Fin.elim0

example : ((hochschildMulAdjacent (surroundedIdealFaceIndex 1 0 0 (0 : Fin 1))
      (surroundedIdealWord ℚ A I 1 0 2 prefix block suffix)) (1 : Fin 2)).1 0 0 = 1 := by
  have h := surroundedIdealWord_mulAdjacent ℚ A I 1 0 0 prefix block suffix (0 : Fin 1)
  have hv := congrArg (fun f : Fin 2 → A => (f 1).1 0 0) h
  have hp : ((surroundedIdealWord ℚ A I 1 0 1 prefix
      (hochschildMulAdjacent (0 : Fin 1) block) suffix) (1 : Fin 2)).1 0 0 = 1 := by
    change (x * y).1 0 0 = 1
    norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  exact hv.trans hp

example : QuasiIso (cyclicBToFirstTwo ℚ A) :=
  cyclicBToFirstTwo_quasiIso ℚ A ⟨1, fun z => one_mul z⟩

end MathlibExtTest.HochschildExcisionIdealWords
