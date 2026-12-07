/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.TrivialCoefficientHomologyOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneNaturality
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Matrix coefficient H₁ with arbitrary torsion coefficients

The nonabelian integral matrix Lie algebra has native trivial `ZMod 4`
coefficients. Trace paired with the coefficient value gives an earned
bilinear H₁ detector. A trace-one matrix tensor has a native nonzero
class of order four, and the unrestricted abelianization-tensor
comparison records its actual quotient-tensor representative.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace TrivialTorsionMatrixHomologyOneTests

private abbrev L := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev M := TrivialLieModule ℤ L (ZMod 4)
private abbrev C := coefficientComplex ℤ L M
private abbrev A := HomologyOne.Abelianization ℤ L

private def traceLinear : L →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ
private def reduction : M →ₗ[ℤ] ZMod 4 := (TrivialLieModule.equiv ℤ L (ZMod 4)).toLinearMap
private def pairing : L →ₗ[ℤ] M →ₗ[ℤ] ZMod 4 := traceLinear.smulRight reduction

private theorem trace_bracket (x y : L) : traceLinear ⁅x, y⁆ = 0 := by
  change Matrix.trace (x * y - y * x) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private theorem pairing_relation (x y : L) (m : M) :
    pairing ⁅x, y⁆ m + pairing y ⁅x, m⁆ = pairing x ⁅y, m⁆ := by
  change traceLinear ⁅x, y⁆ • reduction m + traceLinear y • reduction ⁅x, m⁆ =
    traceLinear x • reduction ⁅y, m⁆
  rw [trace_bracket, trivial_lie_zero, trivial_lie_zero, map_zero, zero_smul,
    smul_zero, smul_zero, add_zero]

private def detector : C.homology 1 →ₗ[ℤ] ZMod 4 :=
  CoefficientHomologyOne.bilinearDesc ℤ L M pairing pairing_relation

private def e₁₁ : L := Matrix.single 0 0 1
private def oneM : M := (TrivialLieModule.equiv ℤ L (ZMod 4)).symm 1
private def h₁ : C.homology 1 :=
  CoefficientHomologyOne.Trivial.tensorClassMap ℤ L M (e₁₁ ⊗ₜ[ℤ] oneM)

private theorem trace_e₁₁ : traceLinear e₁₁ = 1 := by
  norm_num [traceLinear, e₁₁, Matrix.single, Matrix.trace, Fin.sum_univ_two]

private theorem detector_h₁ : detector h₁ = 1 := by
  change CoefficientHomologyOne.bilinearDesc ℤ L M pairing pairing_relation
    (CoefficientHomologyOne.classOf ℤ L M e₁₁ oneM (trivial_lie_zero _ _)) = 1
  rw [CoefficientHomologyOne.bilinearDesc_classOf]
  change traceLinear e₁₁ • reduction oneM = 1
  rw [trace_e₁₁, one_smul]
  exact (TrivialLieModule.equiv ℤ L (ZMod 4)).apply_symm_apply 1

private theorem four_smul_oneM : (4 : ℤ) • oneM = 0 := by
  apply (TrivialLieModule.equiv ℤ L (ZMod 4)).injective
  simp [oneM, zsmul_eq_mul]

private def double : M →ₗ⁅ℤ,L⁆ M where
  toLinearMap := (2 : ℤ) • LinearMap.id
  map_lie' x m := by rw [trivial_lie_zero, map_zero, trivial_lie_zero]

example : detector h₁ = 1 := detector_h₁

example : h₁ ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [detector_h₁, map_zero] at h'
  norm_num at h'

example : (4 : ℤ) • h₁ = 0 := by
  change (4 : ℤ) • CoefficientHomologyOne.Trivial.tensorClassMap ℤ L M
    (e₁₁ ⊗ₜ[ℤ] oneM) = 0
  rw [← map_smul, ← TensorProduct.tmul_smul, four_smul_oneM, TensorProduct.tmul_zero,
    map_zero]

example : (2 : ℤ) • h₁ ≠ 0 := by
  intro h
  have h' := congrArg detector h
  rw [map_smul, detector_h₁, map_zero] at h'
  norm_num [zsmul_eq_mul] at h'

example : CoefficientHomologyOne.Trivial.tensorEquiv ℤ L M h₁ =
    (HomologyOne.derivedSubmodule ℤ L).mkQ e₁₁ ⊗ₜ[ℤ] oneM :=
  CoefficientHomologyOne.Trivial.tensorEquiv_tensorClassMap_tmul ℤ L M e₁₁ oneM

example (x y : L) (m : M) :
    CoefficientHomologyOne.Trivial.tensorClassMap ℤ L M (⁅x, y⁆ ⊗ₜ[ℤ] m) = 0 :=
  CoefficientHomologyOne.Trivial.tensorClassMap_bracket ℤ L M x y m

example : detector
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M double) 1 h₁) = 2 := by
  change detector (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M double) 1
    (CoefficientHomologyOne.classMap ℤ L M
      (CoefficientHomologyOne.Trivial.tensorCycles ℤ L M (e₁₁ ⊗ₜ[ℤ] oneM)))) = 2
  rw [CoefficientHomologyOne.classMap_naturality]
  change detector (CoefficientHomologyOne.classOf ℤ L M e₁₁ (double oneM)
    (trivial_lie_zero _ _)) = 2
  rw [CoefficientHomologyOne.bilinearDesc_classOf]
  change traceLinear e₁₁ • reduction ((2 : ℤ) • oneM) = 2
  rw [trace_e₁₁, one_smul, map_smul]
  norm_num [reduction, oneM, zsmul_eq_mul]

example : CoefficientHomologyOne.Trivial.tensorEquiv ℤ L M
    (HomologicalComplex.homologyMap (coefficientComplexMap ℤ L M double) 1 h₁) =
      double.toLinearMap.lTensor A
        ((HomologyOne.derivedSubmodule ℤ L).mkQ e₁₁ ⊗ₜ[ℤ] oneM) := by
  rw [← CoefficientHomologyOne.inputHomologyMap_eq_native]
  rw [CoefficientHomologyOne.Trivial.tensorEquiv_naturality]
  rw [CoefficientHomologyOne.Trivial.tensorEquiv_tensorClassMap_tmul]

end TrivialTorsionMatrixHomologyOneTests
