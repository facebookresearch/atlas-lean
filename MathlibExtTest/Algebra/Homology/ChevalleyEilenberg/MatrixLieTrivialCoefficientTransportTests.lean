/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientLieHomologyNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyRankOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.TrivialCoefficientHomologyOne
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Nonabelian matrix Lie transport with trivial torsion coefficients

Trace is a native Lie map from the two-by-two integral matrix algebra
to the abelian integral Lie algebra. Identity on underlying `ZMod 4`
coefficients is equivariant between the two native trivial Lie modules.
The actual coefficient chain map transports a trace-one matrix tensor
to the target generator class. Native target invariant coordinates
detect a nonzero source class and distinguish its order-four behavior.
-/

@[expose] public section
noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

namespace MatrixLieTrivialCoefficientTransportTests

private abbrev L := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing ℤ := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ ℤ := LieAlgebra.ofAssociativeAlgebra
private abbrev M := TrivialLieModule ℤ L (ZMod 4)
private abbrev N := TrivialLieModule ℤ ℤ (ZMod 4)
private def mEquiv : M ≃ₗ[ℤ] ZMod 4 := TrivialLieModule.equiv ℤ L (ZMod 4)
private def nEquiv : N ≃ₗ[ℤ] ZMod 4 := TrivialLieModule.equiv ℤ ℤ (ZMod 4)
private def oneM : M := mEquiv.symm 1
private def oneN : N := nEquiv.symm 1
private def e₁₁ : L := Matrix.single 0 0 1
private def e₁₂ : L := Matrix.single 0 1 1
private def e₂₁ : L := Matrix.single 1 0 1

private def traceLinear : L →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ
private theorem trace_bracket (a b : L) : traceLinear ⁅a, b⁆ = 0 := by
  change Matrix.trace (a * b - b * a) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def traceLie : L →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := traceLinear
  map_lie' a b := by
    rw [trace_bracket, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

private def coefficientMap : M →ₗ[ℤ] N := nEquiv.symm.toLinearMap.comp mEquiv.toLinearMap
private theorem coefficient_equivariant (x : L) (m : M) :
    coefficientMap ⁅x, m⁆ = ⁅traceLie x, coefficientMap m⁆ := by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero]

private def nativeMap := CoefficientLieMap.complexMap ℤ traceLie coefficientMap coefficient_equivariant
private abbrev CM := coefficientComplex ℤ L M
private abbrev CN := coefficientComplex ℤ ℤ N
private def sourceClass : CM.homology 1 :=
  CoefficientHomologyOne.classOf ℤ L M e₁₁ oneM (trivial_lie_zero _ _)
private def targetClass : CN.homology 1 :=
  CoefficientHomologyOne.classOf ℤ ℤ N 1 oneN (trivial_lie_zero _ _)

private theorem trace_e₁₁ : traceLie e₁₁ = 1 := by
  norm_num [traceLie, traceLinear, e₁₁, Matrix.single, Matrix.trace, Fin.sum_univ_two]

private theorem coefficientMap_one : coefficientMap oneM = oneN := by
  rw [coefficientMap, LinearMap.comp_apply]
  exact congrArg nEquiv.symm (mEquiv.apply_symm_apply 1)

private theorem native_sourceClass : HomologicalComplex.homologyMap nativeMap 1 sourceClass = targetClass := by
  rw [CoefficientLieMap.classOf_one_naturality, trace_e₁₁, coefficientMap_one]

private def invariantOne : LieModule.maxTrivSubmodule ℤ ℤ N :=
  ⟨oneN, fun x => trivial_lie_zero x oneN⟩

private def readTarget : CN.homology 1 →ₗ[ℤ] ZMod 4 :=
  nEquiv.toLinearMap.comp ((LieModule.maxTrivSubmodule ℤ ℤ N).toSubmodule.subtype.comp
    (CoefficientHomologyOne.rankOneEquiv ℤ ℤ N (LinearEquiv.refl ℤ ℤ)).toLinearMap)

private theorem readTarget_class : readTarget targetClass = 1 := by
  change nEquiv ((CoefficientHomologyOne.rankOneEquiv ℤ ℤ N (LinearEquiv.refl ℤ ℤ)
    (CoefficientHomologyOne.classOf ℤ ℤ N 1 invariantOne _)).val) = 1
  rw [CoefficientHomologyOne.rankOneEquiv_classOf]
  exact nEquiv.apply_symm_apply 1

private theorem readTarget_source : readTarget (HomologicalComplex.homologyMap nativeMap 1 sourceClass) = 1 := by
  rw [native_sourceClass, readTarget_class]

example : (nativeMap.f 1)
    (HomologyOne.generator ℤ L e₁₁ ⊗ₜ[ℤ] oneM) =
      HomologyOne.generator ℤ ℤ 1 ⊗ₜ[ℤ] oneN := by
  rw [HomologyOne.generator_eq_ιMulti, CoefficientLieMap.complexMap_f_ιMulti_tmul,
    coefficientMap_one, HomologyOne.generator_eq_ιMulti]
  have h : traceLie ∘ (fun _ : Fin 1 => e₁₁) = (fun _ : Fin 1 => (1 : ℤ)) := by
    funext i
    exact trace_e₁₁
  rw [h]

example : HomologicalComplex.homologyMap nativeMap 1 sourceClass = targetClass := native_sourceClass

example : readTarget (HomologicalComplex.homologyMap nativeMap 1 sourceClass) = 1 := readTarget_source

example : sourceClass ≠ 0 := by
  intro h
  have h' := congrArg (fun z => readTarget (HomologicalComplex.homologyMap nativeMap 1 z)) h
  rw [readTarget_source, map_zero, map_zero] at h'
  norm_num at h'

example : (2 : ℤ) • sourceClass ≠ 0 := by
  intro h
  have h' := congrArg (fun z => readTarget (HomologicalComplex.homologyMap nativeMap 1 z)) h
  rw [map_smul, map_smul, readTarget_source, map_zero, map_zero] at h'
  norm_num [zsmul_eq_mul] at h'

example : (4 : ℤ) • sourceClass = 0 := by
  have hm : (4 : ℤ) • oneM = 0 := by
    apply mEquiv.injective
    norm_num [oneM, zsmul_eq_mul]
  change (4 : ℤ) • CoefficientHomologyOne.classMap ℤ L M
    (CoefficientHomologyOne.pureCycle ℤ L M e₁₁ oneM _) = 0
  rw [← map_smul]
  have hp : (4 : ℤ) • CoefficientHomologyOne.pureCycle ℤ L M e₁₁ oneM
      (trivial_lie_zero _ _) = 0 := by
    apply Subtype.ext
    change (4 : ℤ) • (e₁₁ ⊗ₜ[ℤ] oneM) = 0
    rw [← TensorProduct.tmul_smul, hm, TensorProduct.tmul_zero]
  rw [hp, map_zero]

example : CoefficientHomologyOne.inputHomologyMap ℤ traceLie coefficientMap coefficient_equivariant
    sourceClass = targetClass := by
  rw [CoefficientLieMap.inputMap_one_eq_native]
  exact native_sourceClass

example : HomologicalComplex.homologyMap nativeMap 0
    (CoefficientHomologyZero.classOf ℤ L M oneM) =
      CoefficientHomologyZero.classOf ℤ ℤ N oneN := by
  rw [CoefficientLieMap.classOf_zero_naturality, coefficientMap_one]

example : HomologicalComplex.homologyMap nativeMap 1
    (CoefficientHomologyOne.Trivial.tensorClassMap ℤ L M (⁅e₁₂, e₂₁⁆ ⊗ₜ[ℤ] oneM)) = 0 := by
  rw [CoefficientHomologyOne.Trivial.tensorClassMap_bracket, map_zero]

end MatrixLieTrivialCoefficientTransportTests
