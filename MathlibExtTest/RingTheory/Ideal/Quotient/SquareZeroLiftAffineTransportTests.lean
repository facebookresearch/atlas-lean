/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroLiftAffineTransport
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Affine transport between trivial square-zero extensions

The target map sends a nilpotent coefficient `m` to `(2m,m)`. The chosen source
and target lifts are different. The first target nilpotent coordinate of the
transported lift has derivation values `3` and `5`, with origin shifts `−3` and `−1`.
-/

open MvPolynomial

noncomputable section

namespace SquareZeroLiftAffineTransportTest

private abbrev B := TrivSqZeroExt ℤ ℤ
private abbrev C := TrivSqZeroExt ℤ (ℤ × ℤ)
private abbrev P := MvPolynomial (Fin 2) ℤ
private abbrev I := TrivSqZeroExt.kerIdeal ℤ ℤ
private abbrev J := TrivSqZeroExt.kerIdeal ℤ (ℤ × ℤ)

private def g : B →ₐ[ℤ] C :=
  TrivSqZeroExt.map (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).prod LinearMap.id)

private theorem first_snd_g (b : B) : (g b).snd.1 = 2 * b.snd := by
  rw [g, TrivSqZeroExt.snd_map]
  rfl

private theorem hg : I ≤ J.comap g := by
  intro b hb
  change (g b).fst = 0
  rw [g, TrivSqZeroExt.fst_map]
  exact hb

private def bVal (i : Fin 2) : B := if i = 0 then ⟨2, 1⟩ else ⟨3, 0⟩
private def cVal (i : Fin 2) : C := if i = 0 then ⟨2, (5, 0)⟩ else ⟨3, (1, 0)⟩
private def uVal (i : Fin 2) : B := if i = 0 then ⟨2, 4⟩ else ⟨3, 3⟩

local instance : Algebra P B := (aeval bVal).toRingHom.toAlgebra
local instance : Algebra P C := (aeval cVal).toRingHom.toAlgebra
local instance : IsScalarTower ℤ P B := IsScalarTower.of_algHom (aeval bVal)
local instance : IsScalarTower ℤ P C := IsScalarTower.of_algHom (aeval cVal)

private theorem hq : (Ideal.quotientMapₐ J g hg).comp (IsScalarTower.toAlgHom ℤ P (B ⧸ I)) =
    IsScalarTower.toAlgHom ℤ P (C ⧸ J) := by
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk J (g (aeval bVal (X i))) = Ideal.Quotient.mk J (aeval cVal (X i))
  rw [aeval_X, aeval_X]
  apply Ideal.Quotient.eq.mpr
  change (g (bVal i)).fst - (cVal i).fst = 0
  rw [g, TrivSqZeroExt.fst_map]
  fin_cases i <;> decide

private theorem hu : (Ideal.Quotient.mkₐ ℤ I).comp (aeval uVal) =
    IsScalarTower.toAlgHom ℤ P (B ⧸ I) := by
  apply MvPolynomial.algHom_ext
  intro i
  change Ideal.Quotient.mk I (aeval uVal (X i)) = Ideal.Quotient.mk I (aeval bVal (X i))
  rw [aeval_X, aeval_X]
  apply Ideal.Quotient.eq.mpr
  change (uVal i).fst - (bVal i).fst = 0
  fin_cases i <;> decide

private abbrev eB :=
  derivationToSquareZeroEquivLift (R := ℤ) (A := P) I (TrivSqZeroExt.kerIdeal_sq ℤ ℤ)
private abbrev eC :=
  derivationToSquareZeroEquivLift (R := ℤ) (A := P) J (TrivSqZeroExt.kerIdeal_sq ℤ (ℤ × ℤ))
private abbrev transported := Ideal.squareZeroLiftFiberMap I J g hg hq ⟨aeval uVal, hu⟩
private abbrev targetCorrection := eC.symm transported
private abbrev originShift := eC.symm (Ideal.squareZeroLiftFiberMap I J g hg hq (eB 0))

-- Evaluate the actual composite on a nonlinear polynomial, without the affine law.
example : (transported.val (X 0 * X 1)).fst = 6 ∧ (transported.val (X 0 * X 1)).snd.1 = 36 := by
  change (g (aeval uVal (X 0 * X 1))).fst = 6 ∧ (g (aeval uVal (X 0 * X 1))).snd.1 = 36
  rw [map_mul, aeval_X, aeval_X]
  constructor
  · rw [g, TrivSqZeroExt.fst_map]
    change (2 : ℤ) * 3 = 6
    decide
  · rw [first_snd_g, TrivSqZeroExt.snd_mul]
    change 2 * ((2 : ℤ) * 3 + 4 * 3) = 36
    decide

private theorem target_readback (i : Fin 2) :
    ((targetCorrection (X i) : J) : C).snd.1 = if i = 0 then 3 else 5 := by
  change (g (aeval uVal (X i)) - aeval cVal (X i)).snd.1 = _
  rw [aeval_X, aeval_X, TrivSqZeroExt.snd_sub, Prod.fst_sub, first_snd_g]
  fin_cases i <;> norm_num [uVal, cVal]

private theorem shift_readback (i : Fin 2) :
    ((originShift (X i) : J) : C).snd.1 = if i = 0 then -3 else -1 := by
  change (g ((0 : B) + aeval bVal (X i)) - aeval cVal (X i)).snd.1 = _
  rw [zero_add, aeval_X, aeval_X, TrivSqZeroExt.snd_sub, Prod.fst_sub, first_snd_g]
  fin_cases i <;> norm_num [bVal, cVal]

example : ((targetCorrection (X 0) : J) : C).snd.1 = 3 ∧
    ((targetCorrection (X 1) : J) : C).snd.1 = 5 ∧
    ((originShift (X 0) : J) : C).snd.1 = -3 ∧ ((originShift (X 1) : J) : C).snd.1 = -1 :=
  ⟨target_readback 0, target_readback 1, shift_readback 0, shift_readback 1⟩

private abbrev linearPart :=
  (Ideal.squareZeroLiftIdealMap I J g hg hq (TrivSqZeroExt.kerIdeal_sq ℤ (ℤ × ℤ))).compDer
    (eB.symm ⟨aeval uVal, hu⟩)

private theorem linear_readback : ((linearPart (X 0) : J) : C).snd.1 = 6 := by
  change (g (aeval uVal (X 0) - aeval bVal (X 0))).snd.1 = 6
  rw [aeval_X, aeval_X, first_snd_g, TrivSqZeroExt.snd_sub]
  decide

-- Subtracting the origin shift would give 9 instead of 3 at the first variable.
example : ((targetCorrection (X 0) : J) : C).snd.1 ≠
    ((linearPart (X 0) : J) : C).snd.1 - ((originShift (X 0) : J) : C).snd.1 := by
  rw [target_readback 0, linear_readback, shift_readback 0]
  decide

example (d : Derivation ℤ P I) :
    eC.symm (Ideal.squareZeroLiftFiberMap I J g hg hq (eB d)) =
      (Ideal.squareZeroLiftIdealMap I J g hg hq (TrivSqZeroExt.kerIdeal_sq ℤ (ℤ × ℤ))).compDer d +
        originShift :=
  Ideal.squareZeroLiftFiberMap_affine I J g hg hq (TrivSqZeroExt.kerIdeal_sq ℤ ℤ)
    (TrivSqZeroExt.kerIdeal_sq ℤ (ℤ × ℤ)) d

end SquareZeroLiftAffineTransportTest
