/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalComparison
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Noncommutative coefficient boundary coordinates

For the regular coefficient module over `M₂(ℤ)`, the degree-two word with coefficient `E₁₁`
and tail `E₁₂,E₂₁` has boundary
`E₁₂ ⊗ E₂₁ - E₁₁ ⊗ E₁₁ + E₂₁ ⊗ E₁₂`. The `E₁₁ ⊗ E₁₁` coordinate is minus one,
so the boundary is nonzero. Separate unitization values distinguish left and right
multiplication, and the unital comparison transports this same signed boundary.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace NonUnitalCoefficientSignedTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private def E (i j : Fin 2) : A := Matrix.single i j 1
private def left : A →ₙₐ[ℤ] Module.End ℤ A := NonUnitalAlgHom.lmul ℤ A
private def right : Aᵐᵒᵖ →ₙₐ[ℤ] Module.End ℤ A := regularRight

private lemma commute (a : A) (b : Aᵐᵒᵖ) (m : A) :
    left a (right b m) = right b (left a m) :=
  regular_commute a b.unop m

private def tailWord (a : A) : TensorPower ℤ 1 A :=
  PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)

private def sourceWord : A ⊗[ℤ] TensorPower ℤ 2 A :=
  E 0 0 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![E 0 1, E 1 0]

private def signedBoundary : A ⊗[ℤ] TensorPower ℤ 1 A :=
  E 0 1 ⊗ₜ[ℤ] tailWord (E 1 0) - E 0 0 ⊗ₜ[ℤ] tailWord (E 0 0) +
    E 1 0 ⊗ₜ[ℤ] tailWord (E 0 1)

private def entry (i j : Fin 2) : A →ₗ[ℤ] ℤ :=
  (LinearMap.proj j : (Fin 2 → ℤ) →ₗ[ℤ] ℤ).comp
    (LinearMap.proj i : A →ₗ[ℤ] (Fin 2 → ℤ))

private def boundaryCoordinate : (A ⊗[ℤ] TensorPower ℤ 1 A) →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((entry 0 0).smulRight
    ((entry 0 0).comp
      (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => A)
        (0 : Fin 1)).toLinearMap))

private lemma first_product : E 0 0 * E 0 1 = E 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]

private lemma middle_product : E 0 1 * E 1 0 = E 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]

private lemma last_product : E 1 0 * E 0 0 = E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]

private lemma signed_boundary :
    ((complex left right commute).d 2 1).hom sourceWord = signedBoundary := by
  rw [sourceWord, complex_d_two_tprod]
  change (E 0 0 * E 0 1) ⊗ₜ[ℤ] tailWord (E 1 0) -
      E 0 0 ⊗ₜ[ℤ] tailWord (E 0 1 * E 1 0) +
      (E 1 0 * E 0 0) ⊗ₜ[ℤ] tailWord (E 0 1) = signedBoundary
  rw [first_product, middle_product, last_product]
  rfl

example : ((complex left right commute).d 2 1).hom sourceWord =
    E 0 1 ⊗ₜ[ℤ] tailWord (E 1 0) - E 0 0 ⊗ₜ[ℤ] tailWord (E 0 0) +
      E 1 0 ⊗ₜ[ℤ] tailWord (E 0 1) :=
  signed_boundary

private lemma boundaryCoordinate_tmul (m a : A) :
    boundaryCoordinate (m ⊗ₜ[ℤ] tailWord a) = m 0 0 * a 0 0 := by
  let tail := (entry 0 0).comp
    (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => A)
      (0 : Fin 1)).toLinearMap
  have h := TensorProduct.lift.tmul (f' := (entry 0 0).smulRight tail) m (tailWord a)
  change boundaryCoordinate (m ⊗ₜ[ℤ] tailWord a) = (entry 0 0 m) • tail (tailWord a) at h
  exact h.trans (by
    simp [tail, tailWord, entry]
    rfl)

private lemma signed_boundary_coordinate : boundaryCoordinate signedBoundary = -1 := by
  rw [signedBoundary, map_add, map_sub]
  rw [boundaryCoordinate_tmul, boundaryCoordinate_tmul, boundaryCoordinate_tmul]
  norm_num [E]

example : boundaryCoordinate (((complex left right commute).d 2 1).hom sourceWord) = -1 := by
  rw [signed_boundary]
  exact signed_boundary_coordinate

example : ((complex left right commute).d 2 1).hom sourceWord ≠ 0 := by
  intro h
  have hc := congrArg boundaryCoordinate h
  rw [signed_boundary, signed_boundary_coordinate, map_zero] at hc
  norm_num at hc

example : unitizationRight right (MulOpposite.op (Unitization.mk (2, E 0 1))) (E 0 0) =
    (2 : ℤ) • E 0 0 + E 0 1 := by
  rw [unitizationRight_apply]
  change (2 : ℤ) • E 0 0 + E 0 0 * E 0 1 = _
  rw [first_product]

example : unitizationLeft left (Unitization.mk (3, E 1 0)) (E 0 0) =
    (3 : ℤ) • E 0 0 + E 1 0 := by
  rw [unitizationLeft_apply]
  change (3 : ℤ) • E 0 0 + E 1 0 * E 0 0 = _
  rw [last_product]

example : ((ModuleCat.Algebra.Hochschild.chainComplex ℤ A A).d 2 1).hom
    (((complexIsoUnital (k := ℤ) (A := A) (M := A)).hom.f 2).hom sourceWord) =
      signedBoundary := by
  have hword := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (complexIsoUnital_hom_f (k := ℤ) (A := A) (M := A) 2)) sourceWord
  have hword' : ((complexIsoUnital (k := ℤ) (A := A) (M := A)).hom.f 2).hom sourceWord =
      sourceWord := by
    exact hword.trans (by rfl)
  have hd := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (ModuleCat.Algebra.Hochschild.chainComplex_d ℤ A A 1))
    sourceWord
  refine (congrArg ((ModuleCat.Algebra.Hochschild.chainComplex ℤ A A).d 2 1).hom
    hword').trans (hd.trans ?_)
  change (ModuleCat.Algebra.Hochschild.boundary ℤ A A 1).hom
    (E 0 0 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![E 0 1, E 1 0]) = signedBoundary
  refine (ModuleCat.Algebra.Hochschild.boundary_tprod ℤ A A 1 (E 0 0)
    (![E 0 1, E 1 0] : Fin 2 → A)).trans ?_
  rw [Fin.sum_univ_three]
  have hsign : (-1 : ℤ) ^ (2 : Fin 3).val = 1 := by decide
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, hsign,
    one_smul, neg_one_smul]
  have hfirstIndex : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  have hlastIndex : (2 : Fin 3) = (Fin.last 1).succ := rfl
  rw [hfirstIndex, hlastIndex]
  simp only [ModuleCat.Algebra.Hochschild.faceValue, Fin.cases_zero, Fin.cases_succ,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  have hdropFirst :
      ModuleCat.Algebra.Hochschild.hochschildDropFirst
        (![E 0 1, E 1 0] : Fin 2 → A) = (fun _ : Fin 1 => E 1 0) := by
    funext i
    fin_cases i
    rfl
  have hdropLast :
      ModuleCat.Algebra.Hochschild.hochschildDropLast
        (![E 0 1, E 1 0] : Fin 2 → A) = (fun _ : Fin 1 => E 0 1) := by
    funext i
    fin_cases i
    rfl
  have hmiddleTuple :
      ModuleCat.Algebra.Hochschild.hochschildMulAdjacent (0 : Fin 1)
        (![E 0 1, E 1 0] : Fin 2 → A) = (fun _ : Fin 1 => E 0 1 * E 1 0) := by
    funext i
    fin_cases i
    rfl
  rw [hdropFirst, hmiddleTuple, hdropLast]
  change (E 0 0 * E 0 1) ⊗ₜ[ℤ] tailWord (E 1 0) +
      -(E 0 0 ⊗ₜ[ℤ] tailWord (E 0 1 * E 1 0)) +
      (E 1 0 * E 0 0) ⊗ₜ[ℤ] tailWord (E 0 1) = signedBoundary
  rw [first_product, middle_product, last_product]
  simp only [signedBoundary, sub_eq_add_neg]

end NonUnitalCoefficientSignedTests
