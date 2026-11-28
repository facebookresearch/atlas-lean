/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientCohomologyZero
public import MathlibExt.Algebra.Category.RightLieModuleCat.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases

/-!
# Matrix coefficient cohomology over a ring with zero divisors

For the adjoint action on two-by-two matrices over ZMod 6, the first cochain
coboundary sends the constant coefficient E10, evaluated at E01, to diag(1,-1).
The corresponding right Lie action has the opposite sign.

The identity matrix is invariant and defines a nonzero class in the actual
degree-zero coefficient cohomology. The coefficient map m ↦ m+m sends this
class to another nonzero class, detected by its upper-left entry 2. The
coefficient map m ↦ m+m+m kills that image, since 3·2=0 in ZMod 6.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped ModuleCat.Algebra

namespace MathlibExtTest.CoefficientCohomologyZero

private abbrev R := ZMod 6
private abbrev Mat := Matrix (Fin 2) (Fin 2) R
local instance : Fact (1 < 6) := ⟨by decide⟩
private instance : LieRing Mat := LieRing.ofAssociativeRing
private instance : LieAlgebra R Mat := LieAlgebra.ofAssociativeAlgebra
private instance : LieRingModule Mat Mat := lieRingSelfModule
private instance : LieModule R Mat Mat := lieAlgebraSelfModule

private abbrev X : LieModuleCat R Mat := LieModuleCat.of R Mat Mat
private abbrev U := UniversalEnvelopingAlgebra R Mat
private abbrev N := LieModuleCat.UniversalEnveloping.representObj R Mat X
private abbrev K := leftCoefficientCochainComplex R Mat N
private abbrev H := K.homology 0
private def e01 : Mat := !![0, 1; 0, 0]
private def e10 : Mat := !![0, 0; 1, 0]
private def diagonal : Mat := !![1, 0; 0, -1]
private def empty : ⋀[R]^0 Mat := exteriorPower.ιMulti R 0 Fin.elim0
private def oneWord (x : Mat) : ⋀[R]^1 Mat :=
  exteriorPower.ιMulti R 1 (fun _ => x)
private def zeroCochain : (⋀[R]^0 Mat) →ₗ[R] N :=
  (leftCochainZeroEquiv R Mat N).symm (show N from e10)

private lemma positiveBoundary :
    ((K.d 0 1).hom zeroCochain) (oneWord e01) = (show N from diagonal) := by
  rw [leftCoefficientCochainComplex_d_succ]
  change leftCochainDifferential R Mat N 0 zeroCochain
    (exteriorPower.ιMulti R 1 (fun _ => e01)) = (show N from diagonal)
  rw [leftCochainDifferential_zero_apply]
  change UniversalEnvelopingAlgebra.ι R e01 • zeroCochain empty = (show N from diagonal)
  have hf := (leftCochainZeroEquiv R Mat N).apply_symm_apply (show N from e10)
  change zeroCochain empty = (show N from e10) at hf
  rw [hf, LieModuleCat.UniversalEnveloping.representObj_smul,
    LieModuleCat.UniversalEnveloping.representation_ι]
  change e01 * e10 - e10 * e01 = diagonal
  decide

private def unitInvariant : leftCoefficientInvariants R Mat N :=
  ⟨(show N from (1 : Mat)), by
    intro x
    change @Bracket.bracket Mat
      (LieModuleCat.UniversalEnveloping.restrictObj R Mat N)
      (LieModuleCat.UniversalEnveloping.restrictObj R Mat N).lieRingModule.toBracket
      x (show N from (1 : Mat)) = 0
    rw [LieModuleCat.UniversalEnveloping.restrictObj_lie,
      LieModuleCat.UniversalEnveloping.representObj_smul,
      LieModuleCat.UniversalEnveloping.representation_ι]
    change x * (1 : Mat) - (1 : Mat) * x = 0
    rw [mul_one, one_mul, sub_self]⟩

private def unitClass : H :=
  leftCoefficientCohomologyZeroClass R Mat N unitInvariant
private def double : N →ₗ[U] N := LinearMap.id + LinearMap.id
private def triple : N →ₗ[U] N := double + LinearMap.id
private def doubleInvariant : leftCoefficientInvariants R Mat N :=
  leftCoefficientInvariantsMap R Mat double unitInvariant
private def doubleClass : H :=
  leftCoefficientCohomologyZeroClass R Mat N doubleInvariant
private def detect (h : H) : R :=
  (show Mat from (leftCoefficientCohomologyZeroLinearEquiv R Mat N h).1) 0 0

private lemma detect_zero : detect (0 : H) = 0 := by
  unfold detect
  rw [map_zero]
  rfl

private lemma detect_unit : detect unitClass = 1 := by
  unfold detect unitClass
  rw [leftCoefficientCohomologyZeroLinearEquiv_class]
  rfl

private lemma detect_double : detect doubleClass = 2 := by
  unfold detect doubleClass
  rw [leftCoefficientCohomologyZeroLinearEquiv_class]
  change ((1 : Mat) + (1 : Mat)) 0 0 = (2 : R)
  decide

private lemma triple_double_invariant :
    leftCoefficientInvariantsMap R Mat triple doubleInvariant = 0 := by
  apply Subtype.ext
  change ((1 : Mat) + 1) + ((1 : Mat) + 1) + ((1 : Mat) + 1) = 0
  ext i j
  fin_cases i <;> fin_cases j <;> decide

example :
    ((K.d 0 1).hom zeroCochain) (oneWord e01) = (show N from diagonal) :=
  positiveBoundary

example : (K.d 0 1).hom zeroCochain ≠ (0 : K.X 1) := by
  intro h
  have hz := congrArg (fun f : K.X 1 => (show Mat from f (oneWord e01)) 0 0) h
  change (show Mat from ((K.d 0 1).hom zeroCochain) (oneWord e01)) 0 0 = 0 at hz
  have hv := congrArg (fun m : N => (show Mat from m) 0 0) positiveBoundary
  change (show Mat from ((K.d 0 1).hom zeroCochain) (oneWord e01)) 0 0 = 1 at hv
  exact one_ne_zero (hv.symm.trans hz)

example :
    (RightLieModuleCat.fromLeft X).action e01 (show X from e10) = -diagonal := by
  rw [RightLieModuleCat.fromLeft_action]
  change -(e01 * e10 - e10 * e01) = -diagonal
  decide

example : detect unitClass = (1 : R) := detect_unit

example : unitClass ≠ (0 : H) := by
  intro h
  exact one_ne_zero (detect_unit.symm.trans ((congrArg detect h).trans detect_zero))

example : leftCohomologyZeroCoefficientMap R Mat double unitClass = doubleClass :=
  leftCohomologyZeroCoefficientMap_class R Mat double unitInvariant

example : detect doubleClass = (2 : R) := detect_double

example : doubleClass ≠ (0 : H) := by
  intro h
  have hz : (2 : R) = 0 :=
    detect_double.symm.trans ((congrArg detect h).trans detect_zero)
  exact (by decide : (2 : R) ≠ 0) hz

example : leftCohomologyZeroCoefficientMap R Mat triple doubleClass = (0 : H) := by
  unfold doubleClass
  rw [leftCohomologyZeroCoefficientMap_class, triple_double_invariant]
  apply (leftCoefficientCohomologyZeroLinearEquiv R Mat N).injective
  rw [leftCoefficientCohomologyZeroLinearEquiv_class, map_zero]

end MathlibExtTest.CoefficientCohomologyZero
