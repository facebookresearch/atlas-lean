/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientBaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Integral adjoint coefficient chains modulo six

The scalar extension ℤ → ZMod 6 is tested on the adjoint module of
two-by-two integer matrices, with the coefficient carrier lifted to
universe one. The raw degree comparisons retain a scalar on the exterior
factor. The degree-one differential square has nonzero coordinate minus
two on both routes. Scalar extension kills multiplication by six on the
regular integer module; no homology base-change conclusion is asserted.
-/

set_option autoImplicit false

noncomputable section

open ChevalleyEilenberg
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace CoefficientBaseChangeTests

private abbrev S := ZMod 6
private abbrev L := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M := ULift.{1} L

private def liftAction : L →ₗ⁅ℤ⁆ Module.End ℤ M :=
  (ULift.moduleEquiv (R := ℤ) (M := L)).symm.lieConj.toLieHom.comp (LieAlgebra.ad ℤ L)

private instance : LieRingModule L M := LieRingModule.compLieHom M liftAction
private instance : LieModule ℤ L M := LieModule.compLieHom M liftAction

private lemma lifted_lie (x m : L) :
    ⁅x, (ULift.up m : M)⁆ = (ULift.up ⁅x, m⁆ : M) := by
  change ((ULift.moduleEquiv (R := ℤ) (M := L)).symm.lieConj
    (LieAlgebra.ad ℤ L x)) (ULift.up m) = ULift.up ⁅x, m⁆
  rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply, LieAlgebra.ad_apply]
  rfl

private def x : L := Matrix.single 0 1 1
private def y : L := Matrix.single 1 0 1
private def h : L := Matrix.single 0 0 1 - Matrix.single 1 1 1

private lemma commutator : ⁅x, y⁆ = h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, x, y, h, Matrix.single]

private abbrev LS := S ⊗[ℤ] L
private abbrev MS := S ⊗[ℤ] M
private def xs : LS := (1 : S) ⊗ₜ[ℤ] x
private def ys : LS := (1 : S) ⊗ₜ[ℤ] y
private def my : MS := (1 : S) ⊗ₜ[ℤ] (ULift.up y : M)
private def mh : MS := (1 : S) ⊗ₜ[ℤ] (ULift.up h : M)

private def coordinate (i j : Fin 2) : L →ₗ[ℤ] ℤ where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coefficientCoordinate : M →ₗ[ℤ] ℤ :=
  (coordinate 0 0).comp (ULift.moduleEquiv (R := ℤ) (M := L)).toLinearMap

private def scalarCoordinate : MS →ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.rid ℤ S S).toLinearMap.comp
    (coefficientCoordinate.baseChange S)

private lemma scalarCoordinate_tmul (s : S) (m : M) :
    scalarCoordinate (s ⊗ₜ[ℤ] m) = coefficientCoordinate m • s := by
  change (TensorProduct.AlgebraTensorModule.rid ℤ S S)
    (coefficientCoordinate.baseChange S (s ⊗ₜ[ℤ] m)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul]

private def detectorZero : (⋀[S]^0 LS) ⊗[S] MS →ₗ[S] S :=
  (TensorProduct.lid S S).toLinearMap.comp
    (TensorProduct.map (exteriorPower.zeroEquiv S LS).toLinearMap scalarCoordinate)

private lemma detectorZero_tmul (a : ⋀[S]^0 LS) (m : MS) :
    detectorZero (a ⊗ₜ[S] m) = exteriorPower.zeroEquiv S LS a * scalarCoordinate m := by
  change (TensorProduct.lid S S)
    (TensorProduct.map (exteriorPower.zeroEquiv S LS).toLinearMap scalarCoordinate
      (a ⊗ₜ[S] m)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

private def word : (⋀[ℤ]^1 L) ⊗[ℤ] M :=
  exteriorPower.ιMulti ℤ 1 (fun _ => x) ⊗ₜ[ℤ] (ULift.up y : M)
private def input : S ⊗[ℤ] ((⋀[ℤ]^1 L) ⊗[ℤ] M) := (2 : S) ⊗ₜ[ℤ] word
private def targetWord : (⋀[S]^1 LS) ⊗[S] MS :=
  ((2 : S) • exteriorPower.ιMulti S 1 (fun _ => xs)) ⊗ₜ[S] my

private abbrev E (n : ℕ) := coefficientBaseChangeEquiv ℤ S L M n

private lemma forward_word : E 1 input = targetWord :=
  coefficientBaseChangeEquiv_tmul_ιMulti ℤ S L M 1 2 (fun _ => x) (ULift.up y)

private lemma extended_action : ⁅xs, my⁆ = mh := by
  rw [xs, my, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lifted_lie, commutator]
  rfl

private lemma target_boundary :
    coefficientDifferential S LS MS 0 targetWord =
      (2 : S) • -(exteriorPower.ιMulti S 0 Fin.elim0 ⊗ₜ[S] mh) := by
  rw [targetWord, ← TensorProduct.smul_tmul', map_smul, coefficientDifferential_ι_tmul,
    extended_action]

private lemma boundary_value :
    detectorZero (coefficientDifferential S LS MS 0 targetWord) = (-2 : S) := by
  rw [target_boundary, map_smul, map_neg, detectorZero_tmul,
    exteriorPower.zeroEquiv_ιMulti, one_mul, mh, scalarCoordinate_tmul]
  change (2 : S) * -((1 : ℤ) • (1 : S)) = (-2 : S)
  rw [one_smul, mul_neg_one]

private lemma differential_square :
    E 0 ((coefficientDifferential ℤ L M 0).baseChange S input) =
      coefficientDifferential S LS MS 0 (E 1 input) := by
  have h := LinearMap.congr_fun (coefficientBaseChangeEquiv_differential ℤ S L M 0) input
  change E 0 ((coefficientDifferential ℤ L M 0).baseChange S input) =
    coefficientDifferential S LS MS 0 (E 1 input) at h
  exact h

example : ⁅x, (ULift.up y : M)⁆ = (ULift.up h : M) := by
  rw [lifted_lie, commutator]

example : ⁅xs, my⁆ = mh := extended_action

example : E 1 input = targetWord := forward_word

example : (E 1).symm targetWord = input :=
  coefficientBaseChangeEquiv_symm_word ℤ S L M 1 2 (fun _ => x) (ULift.up y)

example : detectorZero (coefficientDifferential S LS MS 0 (E 1 input)) = (-2 : S) := by
  rw [forward_word]
  exact boundary_value

example : detectorZero (E 0 ((coefficientDifferential ℤ L M 0).baseChange S input)) =
    (-2 : S) := by
  rw [differential_square, forward_word]
  exact boundary_value

example : coefficientDifferential S LS MS 0 (E 1 input) ≠ 0 := by
  intro hz
  have hv := boundary_value
  rw [← forward_word, hz, map_zero] at hv
  exact (by decide : (0 : S) ≠ -2) hv

private def pair : Fin 2 → L := ![x, y]

example : E 2 ((2 : S) ⊗ₜ[ℤ]
      (exteriorPower.ιMulti ℤ 2 pair ⊗ₜ[ℤ] (ULift.up x : M))) =
    ((2 : S) • exteriorPower.ιMulti S 2 (fun i => (1 : S) ⊗ₜ[ℤ] pair i)) ⊗ₜ[S]
      ((1 : S) ⊗ₜ[ℤ] (ULift.up x : M)) :=
  coefficientBaseChangeEquiv_tmul_ιMulti ℤ S L M 2 2 pair (ULift.up x)

example :
    (E 1).toLinearMap.comp ((coefficientDifferential ℤ L M 1).baseChange S) =
      (coefficientDifferential S LS MS 1).comp (E 2).toLinearMap :=
  coefficientBaseChangeEquiv_differential ℤ S L M 1

example :
    (E 1).symm.toLinearMap.comp (coefficientDifferential S LS MS 1) =
      ((coefficientDifferential ℤ L M 1).baseChange S).comp (E 2).symm.toLinearMap :=
  coefficientBaseChangeEquiv_symm_differential ℤ S L M 1

private def twice : M →ₗ⁅ℤ,L⁆ M := (2 : ℤ) • LieModuleHom.id

example :
    (E 1).toLinearMap.comp ((twice.toLinearMap.lTensor (⋀[ℤ]^1 L)).baseChange S) =
      ((twice.toLinearMap.baseChange S).lTensor (⋀[S]^1 LS)).comp (E 1).toLinearMap :=
  coefficientBaseChangeEquiv_naturality ℤ S L M twice.toLinearMap 1

example : twice.toLinearMap.baseChange S ⁅xs, my⁆ =
    ⁅xs, twice.toLinearMap.baseChange S my⁆ :=
  coefficientBaseChange_map_lie ℤ S L M twice xs my

private def six : ℤ →ₗ[ℤ] ℤ := (6 : ℤ) • LinearMap.id
private def scalarUnit : S ⊗[ℤ] ℤ := (1 : S) ⊗ₜ[ℤ] (1 : ℤ)

example : Function.Injective six := by
  intro a b he
  change (6 : ℤ) * a = 6 * b at he
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) he

example : six.baseChange S scalarUnit = 0 := by
  rw [scalarUnit, LinearMap.baseChange_tmul]
  change (1 : S) ⊗ₜ[ℤ] (6 • (1 : ℤ)) = 0
  rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S (6 : ℤ)]
  norm_num

example : scalarUnit ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.AlgebraTensorModule.rid ℤ S S) hz
  rw [scalarUnit, TensorProduct.AlgebraTensorModule.rid_tmul, map_zero, one_smul] at h
  exact (by decide : (1 : S) ≠ 0) h

end CoefficientBaseChangeTests
