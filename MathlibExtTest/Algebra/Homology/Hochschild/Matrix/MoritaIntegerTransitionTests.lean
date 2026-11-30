/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.StableMorita
public import MathlibExtTest.Algebra.Homology.Hochschild.Matrix.MoritaTests
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Nonzero integer words under finite corners and size transitions

The coefficient five and the algebra factor two give a tensor word detected by multiplication
with value ten. Both corners in size two return that actual word under trace. Zero extension
from size two to size three preserves the same trace value. The two corner maps agree on
homology by their earned inverse relationship with finite trace, although their matrix
coefficients occupy different entries. No homology or invertibility outcome is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct

namespace MathlibExtTest.HochschildMoritaIntegerTransitions

attribute [local instance] Coefficients.leftModule Coefficients.rightModule
  Coefficients.commute Coefficients.leftTower Coefficients.rightTower
  ModuleCat.Algebra.Hochschild.uliftSMulCommClass

private abbrev V := ULift.{1} ℤ ⊗[ℤ] TensorPower ℤ 1 ℤ
private abbrev v : V := ULift.up (5 : ℤ) ⊗ₜ[ℤ]
  PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (2 : ℤ))
private abbrev oneFactor : TensorPower ℤ 1 ℤ ≃ₗ[ℤ] ℤ :=
  PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 => ℤ) 0

private def productPair : ℤ →ₗ[ℤ] TensorPower ℤ 1 ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => a * oneFactor b)
    (fun a b c => by ring)
    (fun r a b => by simp only [smul_eq_mul]; ring)
    (fun a b c => by rw [map_add]; ring)
    (fun r a b => by rw [map_smul]; simp only [smul_eq_mul]; ring)
private def detector : V →ₗ[ℤ] ℤ :=
  (TensorProduct.lift productPair).comp
    (coefficientUnliftEquiv ℤ ℤ ℤ 1).toLinearMap

private theorem detector_value : detector v = (10 : ℤ) := by
  change TensorProduct.lift productPair
    (coefficientUnliftEquiv ℤ ℤ ℤ 1 v) = 10
  rw [coefficientUnliftEquiv_tprod, TensorProduct.lift.tmul]
  change (5 : ℤ) * oneFactor (PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (2 : ℤ))) = 10
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  norm_num

private def corner (b : Fin 2) := Morita.cornerChainMapAt.{1} ℤ ℤ ℤ (Fin 2) b
private def trace2 := traceChainMapAt.{1} ℤ ℤ ℤ (Fin 2)
private def trace3 := traceChainMapAt.{1} ℤ ℤ ℤ (Fin 3)
private def growth := StableMorita.finiteTransitionAt.{1} ℤ ℤ ℤ (show 1 ≤ 2 by decide)
private def atCorner (b : Fin 2) := ((corner b).f 1).hom v

private theorem corner_trace_value (b : Fin 2) :
    (trace2.f 1).hom (atCorner b) = v := by
  have h : corner b ≫ trace2 = 𝟙 _ :=
    Morita.cornerChainMapAt_comp_trace.{1} ℤ ℤ ℤ (Fin 2) b
  have hv := congrArg (fun f => (f.f 1).hom v) h
  change (trace2.f 1).hom (((corner b).f 1).hom v) = v at hv
  exact hv

private theorem growth_trace_value (b : Fin 2) :
    (trace3.f 1).hom ((growth.f 1).hom (atCorner b)) = v := by
  have h : growth ≫ trace3 = trace2 :=
    StableMorita.finiteTransitionAt_comp_trace.{1} ℤ ℤ ℤ (show 1 ≤ 2 by decide)
  have hv := congrArg (fun f => (f.f 1).hom (atCorner b)) h
  have hg : (trace3.f 1).hom ((growth.f 1).hom (atCorner b)) =
      (trace2.f 1).hom (atCorner b) := by
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using hv
  exact hg.trans (corner_trace_value b)

example : detector v = (10 : ℤ) := detector_value

example : v ≠ 0 := by
  intro h
  have hz : detector v = 0 := (congrArg detector h).trans detector.map_zero
  have : (10 : ℤ) = 0 := detector_value.symm.trans hz
  norm_num at this

example : detector ((trace2.f 1).hom (atCorner 0)) = (10 : ℤ) := by
  rw [corner_trace_value, detector_value]

example : detector ((trace2.f 1).hom (atCorner 1)) = (10 : ℤ) := by
  rw [corner_trace_value, detector_value]

example : detector ((trace3.f 1).hom ((growth.f 1).hom (atCorner 0))) = (10 : ℤ) := by
  rw [growth_trace_value, detector_value]

example : detector ((trace3.f 1).hom ((growth.f 1).hom (atCorner 1))) = (10 : ℤ) := by
  rw [growth_trace_value, detector_value]

example : HomologicalComplex.homologyMap (corner 0) 0 =
    HomologicalComplex.homologyMap (corner 1) 0 :=
  MathlibExtTest.HochschildMatrixMorita.corner_choice_homology.{1} ℤ ℤ ℤ (Fin 2) 0 1 0

example : (Matrix.single (0 : Fin 2) 0 (5 : ℤ)) 0 0 = 5 := by
  norm_num [Matrix.single_apply]

example : (Matrix.single (1 : Fin 2) 1 (5 : ℤ)) 0 0 = 0 := by
  norm_num [Matrix.single_apply]

example : (growth.f 1).hom (atCorner 1) =
    ULift.up (Matrix.zeroExtend (show 2 ≤ 3 by decide)
      (Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (5 : ℤ))) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun _ : Fin 1 =>
        Matrix.zeroExtend (show 2 ≤ 3 by decide)
          (Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (2 : ℤ))) := by
  have hc : atCorner 1 = ULift.up (Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (5 : ℤ)) ⊗ₜ[ℤ]
      PiTensorProduct.tprod ℤ (fun _ : Fin 1 => Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (2 : ℤ)) :=
    Morita.cornerChainMapAt_f_tprod.{1} ℤ ℤ ℤ (Fin 2) 1 1 (5 : ℤ)
      (fun _ : Fin 1 => (2 : ℤ))
  exact (congrArg (growth.f 1).hom hc).trans
    (StableMorita.finiteTransitionAt_f_tprod.{1} ℤ ℤ ℤ (show 1 ≤ 2 by decide)
      1 (Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (5 : ℤ))
      (fun _ : Fin 1 => Matrix.singleLinearMap ℤ (1 : Fin 2) 1 (2 : ℤ)))

end MathlibExtTest.HochschildMoritaIntegerTransitions
