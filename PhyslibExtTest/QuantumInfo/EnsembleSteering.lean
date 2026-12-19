/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EnsembleSteering
import QuantumInfo.States.Entanglement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Complex

namespace EnsembleSteeringExamples

private noncomputable def phaseKet (flip : Bool) : Ket (Fin 2) where
  vec := if flip then ![4/5, -(3/5) * I] else ![3/5, (4/5) * I]
  normalized' := by cases flip <;> norm_num [Fin.sum_univ_two, norm_mul]

private noncomputable def states (k : Fin 4) : Ket (Fin 2) :=
  if k = 0 then Ket.basis 0 else if k = 1 then Ket.basis 1 else phaseKet (k = 3)

private noncomputable def e : PEnsemble (Fin 2) (Fin 4) := ⟨states, ProbDistribution.uniform⟩

private lemma mean_uniform : Ensemble.mix (Ensemble.toMEnsemble e) = MState.uniform := by
  apply MState.ext
  ext a c
  change (Ensemble.mix (Ensemble.toMEnsemble e)).m a c = MState.uniform.m a c
  rw [Ensemble.mix_of]
  change (∑ j : Fin 4, ((ProbDistribution.uniform j : ℝ) • (MState.pure (states j)).m)) a c =
    (Matrix.diagonal fun k : Fin 2 ↦ ((ProbDistribution.uniform k : ℝ) : ℂ)) a c
  simp only [Matrix.sum_apply, Matrix.smul_apply, MState.pure_apply, ProbDistribution.uniform_def,
    Fin.sum_univ_four]
  fin_cases a <;> fin_cases c <;>
    norm_num [states, phaseKet, Ket.basis, Ket.apply, Matrix.diagonal_apply, Complex.ext_iff,
      map_ofNat]


-- Four distinct labels but only two ancillary dimensions. The third outcome has imaginary
-- off-diagonal entry -3i/25; transposing or conjugating the output would reverse the sign.
example : ∃ M : POVM (Fin 4) (Fin 2),
    (M.ancillaOutcomeState 2 (MState.pure (Ket.MES (Fin 2)))).mat 0 1 = -(3/25) * I ∧
    ∀ i, (M.ancillaOutcomeState i (MState.pure (Ket.MES (Fin 2)))).trace = 1/4 := by
  obtain ⟨M, h⟩ := PEnsemble.exists_steering_POVM e MState.uniform (Ket.MES (Fin 2))
    mean_uniform (traceRight_pure_MES _)
  refine ⟨M, ?_, fun i ↦ ?_⟩
  · rw [h]; change ((ProbDistribution.uniform (2 : Fin 4) : ℝ) : ℂ) *
      (MState.pure (states 2)).m 0 1 = _
    norm_num [states, phaseKet, MState.pure_apply, Ket.apply, Complex.ext_iff, map_ofNat]
  · rw [h, HermitianMat.trace_smul, MState.tr, mul_one]
    change (ProbDistribution.uniform i : ℝ) = _
    norm_num

end EnsembleSteeringExamples
