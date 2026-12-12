/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.AverageGateFidelity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open HaarGateFidelity MeasureTheory Matrix Complex
open scoped Matrix Kronecker Matrix.Norms.Elementwise

namespace AverageGateFidelityExamples

private abbrev Q := Fin 2
private abbrev G := Matrix.unitaryGroup Q ℂ
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

-- The swapped off-diagonal of the two-copy projector has Haar average 1/6. Dropping SWAP
-- from the moment formula would give zero for this entry.
example :
    let ν := (haarProbability Q).val
    (∫ V : G, ((columnState 0 V).m ⊗ₖ (columnState 0 V).m) ∂ν) (0,1) (1,0) = 1/6 := by
  intro ν
  let : ν.IsHaarMeasure := (haarProbability Q).property.1
  let : IsProbabilityMeasure ν := (haarProbability Q).property.2
  rw [pure_projector_second_moment ν]
  norm_num [Matrix.smul_apply, Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private def phaseGate : G := ⟨Matrix.diagonal ![1,I], by
  rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i; fin_cases i <;> simp [Unitary.mem_iff]⟩

private lemma bell_entry (a b c d : Q) : (MState.pure (Ket.MES Q)).m (a,b) (c,d) =
    (if a=b then 1 else 0) * (if c=d then 1 else 0) / (2:ℂ) := by
  rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma bell_sum (Φ : CPTPMap Q Q) : entanglementFidelity Φ =
    (∑ i : Q, ∑ j : Q, Φ.map (Matrix.single i j 1) i j).re / 4 := by
  unfold entanglementFidelity MState.exp_val; rw [HermitianMat.inner_eq_re_trace]
  let B := MState.pure (Ket.MES Q)
  change ((((CPTPMap.id (dIn := Q)).prod Φ) B).m * B.m).trace.re = _
  have he (a b c d : Q) : (((CPTPMap.id (dIn := Q)).prod Φ) B).m (a,b) (c,d) =
      Φ.map (Matrix.single a c 1) b d / 2 := by
    change ((MatrixMap.id Q ℂ).kron Φ.map B.m) (a,b) (c,d) = _
    rw [MatrixMap.kron_def]; simp only [MatrixMap.id, LinearMap.id_apply, B, bell_entry]
    fin_cases a <;> fin_cases c <;>
      norm_num [Fin.sum_univ_two, Matrix.single, Matrix.one_apply] <;> ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, he, B, bell_entry]; norm_num; ring

-- S = diag(1,i) is not self-adjoint. Comparing the identity channel to S gives 2/3;
-- comparing S to itself gives 1 and checks that the correction really uses the adjoint.
example : averageGateFidelity 0 (CPTPMap.id (dIn := Q)) phaseGate = 2/3 ∧
    averageGateFidelity 1 (CPTPMap.ofUnitary phaseGate) phaseGate = 1 := by
  constructor <;> rw [average_eq_entanglement, bell_sum]
  · have h (A : Matrix Q Q ℂ) : (((CPTPMap.ofUnitary (star phaseGate)).compose
        (CPTPMap.id (dIn := Q))).map A) = phaseGate.valᴴ * A * phaseGate.val := by
      change phaseGate.valᴴ * A * phaseGate.valᴴᴴ = _; rw [Matrix.conjTranspose_conjTranspose]
    simp_rw [h]; norm_num [phaseGate, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single,
      Matrix.diagonal_apply, Complex.mul_re, Complex.mul_im]
  · have h (A : Matrix Q Q ℂ) : (((CPTPMap.ofUnitary (star phaseGate)).compose
        (CPTPMap.ofUnitary phaseGate)).map A) = A := by
      change phaseGate.valᴴ * (phaseGate.val * A * phaseGate.valᴴ) * phaseGate.valᴴᴴ = A
      have hu : phaseGate.valᴴ * phaseGate.val = 1 := Matrix.UnitaryGroup.star_mul_self _
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hu, mul_one]
      rw [← Matrix.mul_assoc, hu, one_mul]
    simp_rw [h]; norm_num [Fin.sum_univ_two, Matrix.single]

-- For a nonunitary example, discarding a qubit and preparing any fixed density state
-- has average fidelity one half against the identity, independently of the prepared state.
example (τ : MState Q) : averageGateFidelity 0 (CPTPMap.replacement τ) (1 : G) = 1/2 := by
  rw [average_eq_entanglement, bell_sum]
  have h (i j : Q) : (((CPTPMap.ofUnitary (star (1 : G))).compose
        (CPTPMap.replacement τ)).map (Matrix.single i j 1)) i j =
      if i=j then τ.m i i else 0 := by
    let A : Matrix Q Q ℂ := Matrix.traceLeft ((Matrix.single i j 1 : Matrix Q Q ℂ) ⊗ₖ τ.m)
    rw [star_one]
    change ((1 : Matrix Q Q ℂ) * A * (1 : Matrix Q Q ℂ)ᴴ : Matrix Q Q ℂ) i j = _
    rw [Matrix.conjTranspose_one]
    dsimp only [A]
    simp only [one_mul, mul_one, Matrix.traceLeft, Matrix.of_apply, Matrix.kronecker_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.single]
  have ht : (τ.m 0 0 + τ.m 1 1).re = 1 := by
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Complex.one_re] using
      congrArg Complex.re τ.tr'
  simp_rw [h]; norm_num [Fin.sum_univ_two, Complex.add_re] at ht ⊢; linarith

-- In dimension one the identity and swap coincide, so the tensor moment is exactly one.
example :
    let G₁ := Matrix.unitaryGroup (Fin 1) ℂ
    letI : MeasurableSpace G₁ := borel G₁
    letI : BorelSpace G₁ := ⟨rfl⟩
    let ν := (haarProbability (Fin 1)).val
    (∫ V : G₁, (columnState 0 V).m ⊗ₖ (columnState 0 V).m ∂ν) (0,0) (0,0) = 1 := by
  dsimp only
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ) := borel _
  let : BorelSpace (Matrix.unitaryGroup (Fin 1) ℂ) := ⟨rfl⟩
  let ν := (haarProbability (Fin 1)).val
  let : ν.IsHaarMeasure := (haarProbability (Fin 1)).property.1
  let : IsProbabilityMeasure ν := (haarProbability (Fin 1)).property.2
  have h := congrArg (fun A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ ↦ A (0,0) (0,0))
    (pure_projector_second_moment ν 0)
  convert h using 1; norm_num [Matrix.smul_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply]

end AverageGateFidelityExamples
