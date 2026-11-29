/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CyclicBoundary
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Matrix.Basis
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Unitless commutators and signed cyclic boundary controls

The upper-row matrices form a genuine nonunital algebra: E01 times any element is zero, so
no right unit exists, while [E00,E01]=E01 is nonzero. Its commutator and Lie-map conversion
use the weak nonunital interface. Separately, in the unital matrix algebra, the two cyclic
exterior chain maps send a wedge to opposite representatives. Their actual degree-one
boundaries have quotient-coordinate values 1 and -1. The cyclic owner retains its original
unital algebra hypotheses; no nonzero homology-class conclusion is asserted.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace MathlibExtTest.UnitlessLieCyclicBoundary

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ

section Unitless

attribute [local instance 100] LieRing.ofNonUnitalAssociativeRing
  LieAlgebra.ofNonUnitalAssociativeAlgebra

private def S : NonUnitalSubalgebra ℚ M where
  carrier := {a | ∀ j, a 1 j = 0}
  zero_mem' _ := rfl
  add_mem' {a b} ha hb j := by
    change a 1 j + b 1 j = 0
    rw [ha j, hb j, add_zero]
  mul_mem' {a b} ha _hb j := by
    change (∑ k : Fin 2, a 1 k * b k j) = 0
    apply Finset.sum_eq_zero
    intro k _
    rw [ha k, zero_mul]
  smul_mem' r a ha j := by
    change r * a 1 j = 0
    rw [ha j, mul_zero]
private abbrev A := S
private def x : A := ⟨Matrix.single 0 0 1, by intro j; norm_num [Matrix.single_apply]⟩
private def y : A := ⟨Matrix.single 0 1 1, by intro j; norm_num [Matrix.single_apply]⟩
private theorem y_ne_zero : y ≠ 0 := by
  intro h
  have hv := congrArg (fun a : A => (a : M) 0 1) h
  norm_num [y, Matrix.single_apply] at hv
private theorem y_mul (a : A) : y * a = 0 := by
  apply Subtype.ext
  ext i j
  have ha (k : Fin 2) : (a : M) 1 k = 0 := a.property k
  fin_cases i <;> fin_cases j <;>
    norm_num [y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, ha]
private theorem bracket_value : ⁅x, y⁆ = y := by
  rw [LieRing.of_nonunital_associative_ring_bracket]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

example : ⁅x, y⁆ = y := bracket_value
example : ⁅x, y⁆ ≠ 0 := by rw [bracket_value]; exact y_ne_zero
example : ¬ ∃ e : A, ∀ a : A, a * e = a := by
  rintro ⟨e, he⟩
  exact y_ne_zero ((he y).symm.trans (y_mul e))
example : (NonUnitalAlgHom.id ℚ A).toLieHom y = y := rfl
example (f : A →ₙₐ[ℚ] A) : f.toLieHom.toLinearMap = (f : A →ₗ[ℚ] A) :=
  NonUnitalAlgHom.toLieHom_toLinearMap f

end Unitless

section Cyclic

open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open ModuleCat.Algebra.Hochschild.Matrix ChevalleyEilenberg
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev X : M := Matrix.single 0 1 1
private abbrev Y : M := Matrix.single 1 0 1
private abbrev word0 (m : M) : NonUnital.chainLevel ℚ M M 0 :=
  m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 0 => Fin.elim0 i)
private abbrev incoming : Module.End ℚ (NonUnital.chainLevel ℚ M M 0) :=
  (((cyclicBicomplex ℚ M).d 1 0).f 0).hom
private theorem incoming_zero : incoming = 0 :=
  (connesComplex_levelMap ℚ M 0).trans
    ((congrArg (fun t : Module.End ℚ (NonUnital.chainLevel ℚ M M 0) => 1 - t)
      (TensorPower.consCyclicOperator_zero ℚ M)).trans (sub_self 1))
private def entry00 : M →ₗ[ℚ] ℚ := (LinearMap.proj 0).comp (LinearMap.proj 0)
private def coefficientRead : NonUnital.chainLevel ℚ M M 0 →ₗ[ℚ] ℚ :=
  entry00.comp ((TensorProduct.rid ℚ M).toLinearMap.comp
    (TensorProduct.map LinearMap.id (TensorPower.zeroEquiv ℚ M).toLinearMap))
private def quotientRead : (NonUnital.chainLevel ℚ M M 0 ⧸ LinearMap.range incoming) →ₗ[ℚ] ℚ :=
  (LinearMap.range incoming).liftQ coefficientRead (by rw [incoming_zero, LinearMap.range_zero];
    exact bot_le)
private def read0 : (connesComplex ℚ M).X 0 →ₗ[ℚ] ℚ :=
  quotientRead.comp (connesComplexXIsoRangeQuotient ℚ M 0).hom.hom

private theorem representative_value (m : M) : read0 (connesRepresentative ℚ M 0 (word0 m)) =
    m 0 0 := by
  have h := congrArg (fun f => f.hom (word0 m)) (connesComplex_X_isoRangeQuotient_π ℚ M 0)
  change (connesComplexXIsoRangeQuotient ℚ M 0).hom.hom
    (connesRepresentative ℚ M 0 (word0 m)) = (LinearMap.range incoming).mkQ (word0 m) at h
  change quotientRead ((connesComplexXIsoRangeQuotient ℚ M 0).hom.hom
    (connesRepresentative ℚ M 0 (word0 m))) = m 0 0
  rw [h]
  change coefficientRead (word0 m) = m 0 0
  change entry00 (TensorProduct.rid ℚ M (TensorProduct.map LinearMap.id
    (TensorPower.zeroEquiv ℚ M).toLinearMap (word0 m))) = m 0 0
  rw [TensorProduct.map_tmul]
  change entry00 (TensorProduct.rid ℚ M (m ⊗ₜ[ℚ]
    PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.tprod ℚ
      (fun i : Fin 0 => (Fin.elim0 i : M))))) = m 0 0
  rw [PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul, one_smul]
  rfl
private def positive := ((cyclicExteriorChainMap ℚ M).f 1).hom
  (exteriorPower.ιMulti ℚ 2 ![X, Y])
private def negative := ((cyclicExteriorWeibelChainMap ℚ M).f 1).hom
  (exteriorPower.ιMulti ℚ 2 ![X, Y])
private theorem opposite : negative = -positive :=
  (cyclicExteriorWeibelChainMap_one_pure ℚ M X Y).trans
    (congrArg Neg.neg (cyclicExteriorChainMap_one_pure ℚ M X Y).symm)
private theorem positive_value : read0 (((connesComplex ℚ M).d 1 0).hom positive) = 1 := by
  rw [positive, cyclicExteriorChainMap_one_boundary, representative_value,
    LieRing.of_associative_ring_bracket]
  norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

example : negative = -positive := opposite
example : read0 (((connesComplex ℚ M).d 1 0).hom positive) = 1 := positive_value
example : read0 (((connesComplex ℚ M).d 1 0).hom negative) = -1 := by
  rw [opposite, map_neg, map_neg, positive_value]
example : ((connesComplex ℚ M).d 1 0).hom positive ≠ 0 := by
  intro h
  have hz : read0 (((connesComplex ℚ M).d 1 0).hom positive) = 0 :=
    (congrArg read0 h).trans read0.map_zero
  have : (1 : ℚ) = 0 := positive_value.symm.trans hz
  norm_num at this

end Cyclic
end MathlibExtTest.UnitlessLieCyclicBoundary
