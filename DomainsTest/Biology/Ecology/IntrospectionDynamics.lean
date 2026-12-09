/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IntrospectionDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for introspection dynamics with different memory spaces

* Memberships: Tit-for-Tat `(1, 0, 1, 0)` and Generous Tit-for-Tat `(1, 1/2, 1, 1/2)` (for
  `c/b = 1/2`) are reactive, ALLD `(0, 0, 0, 0)` is unconditional, and win-stay lose-shift
  `(1, 0, 0, 1)` is memory-one but not reactive.
* Payoffs: ALLD with errors, `p = (1/10, 1/10, 1/10, 1/10)`, against Tit-for-Tat with errors,
  `q = (9/10, 1/10, 9/10, 1/10)`, has a positive, hence primitive, outcome chain with stationary
  distribution `v = (9, 41, 81, 369) / 500`, so for `b = 1`, `c = 1/2` the payoffs are
  `π₁ = 13/100` and `π₂ = 1/100`.
* The convention `π = 0` when `D(p, q, 1) = 0`: for `p = (1, 1, 0, 0)` the column `p̃` of the
  Press–Dyson matrix vanishes.
* At `β = 0` every switch has probability `1/2`; a constant path has time average equal to its
  payoff; the kernel for a memory-one player against a reactive player at `β = 100` is a Markov
  kernel; from ALLD (unconditional) against Tit-for-Tat (reactive) the step stays in `U × R`
  with probability one; and the uniform frequency vector is a rest point of the memory dynamics
  for a constant payoff matrix.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace DomainsTest.Biology.Ecology.IntrospectionDynamics

open Domains.Biology.Ecology.IntrospectionDynamics
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-! ### Memory spaces -/

example : (![1, 0, 1, 0] : Fin 4 → ℝ) ∈ introspectionDynamics.memorySpace 1 := by
  refine ⟨fun i => ?_, rfl, rfl⟩
  fin_cases i <;> norm_num

example : (![1, 1 / 2, 1, 1 / 2] : Fin 4 → ℝ) ∈ introspectionDynamics.memorySpace 1 := by
  refine ⟨fun i => ?_, rfl, rfl⟩
  fin_cases i <;> norm_num

example : (![0, 0, 0, 0] : Fin 4 → ℝ) ∈ introspectionDynamics.memorySpace 2 := by
  refine ⟨fun i => ?_, rfl, rfl, rfl⟩
  fin_cases i <;> norm_num

example : (![1, 0, 0, 1] : Fin 4 → ℝ) ∈ introspectionDynamics.memorySpace 0 ∧
    (![1, 0, 0, 1] : Fin 4 → ℝ) ∉ introspectionDynamics.memorySpace 1 := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · have := h.2.1
    norm_num at this

-- Proposals lie in the memory space with probability one, also for the reactive space.
example : introspectionDynamics.uniform 1 (introspectionDynamics.memorySpace 1)ᶜ = 0 :=
  (uniform_memorySpace 1).2

/-! ### Payoffs of ALLD with errors against Tit-for-Tat with errors -/

private noncomputable def alldε : Fin 4 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 1 / 10]

private noncomputable def tftε : Fin 4 → ℝ := ![9 / 10, 1 / 10, 9 / 10, 1 / 10]

private noncomputable def vε : Fin 4 → ℝ := ![9 / 500, 41 / 500, 81 / 500, 369 / 500]

private theorem alldε_isStrategy : IsStrategy alldε := fun i => by
  fin_cases i <;> norm_num [alldε]

private theorem tftε_isStrategy : IsStrategy tftε := fun i => by
  fin_cases i <;> norm_num [tftε]

private theorem markovMatrix_pos (i j : Fin 4) : 0 < markovMatrix alldε tftε i j := by
  fin_cases i <;> fin_cases j <;> norm_num [markovMatrix, yView, alldε, tftε]

private theorem isPrimitive : (markovMatrix alldε tftε).IsPrimitive :=
  ⟨fun i j => (markovMatrix_pos i j).le, 1, one_pos, fun i j => by
    simpa using markovMatrix_pos i j⟩

private theorem isStationary : IsStationary (markovMatrix alldε tftε) vε := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · ext j
    fin_cases j <;>
      norm_num [vecMul, dotProduct, Fin.sum_univ_four, markovMatrix, yView, alldε, tftε, vε]
  · fin_cases i <;> norm_num [vε]
  · norm_num [Fin.sum_univ_four, vε]

example : introspectionDynamics.payoff 1 (1 / 2) 0 (alldε, tftε) = 13 / 100 := by
  rw [payoff_eq_dotProduct_of_isPrimitive alldε_isStrategy tftε_isStrategy isPrimitive
    isStationary]
  norm_num [dotProduct, Fin.sum_univ_four, payoffX, vε]

example : introspectionDynamics.payoff 1 (1 / 2) 1 (alldε, tftε) = 1 / 100 := by
  rw [payoff_eq_dotProduct_of_isPrimitive alldε_isStrategy tftε_isStrategy isPrimitive
    isStationary]
  norm_num [dotProduct, Fin.sum_univ_four, payoffY, vε]

/-! ### The convention for `D(p, q, 1) = 0` -/

-- For `p = (1, 1, 0, 0)`, `p̃ = (0, 0, 0, 0)` is a column of the Press–Dyson matrix.
example (b c : ℝ) (i : Fin 2) (q : Fin 4 → ℝ) :
    introspectionDynamics.payoff b c i (![1, 1, 0, 0], q) = 0 := by
  have h : pdDet ![1, 1, 0, 0] q 1 = 0 := by
    unfold pdDet
    refine det_eq_zero_of_column_eq_zero 1 fun j => ?_
    fin_cases j <;> simp [pTilde]
  simp [introspectionDynamics.payoff, h]

/-! ### Switching, time averages, the kernel and the memory dynamics -/

example (Δ : ℝ) : introspectionDynamics.switchProbability 0 Δ = 1 / 2 := by
  simp [introspectionDynamics.switchProbability, Real.sigmoid_zero]

example (b c : ℝ) (i : Fin 2) (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    introspectionDynamics.timeAverage b c i 3 (fun _ => x) =
      introspectionDynamics.payoff b c i x := by
  simp only [introspectionDynamics.timeAverage, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  ring

example : IsMarkovKernel (introspectionDynamics 1 (1 / 2) 100 ![0, 1]) :=
  isMarkovKernel_introspectionDynamics _ _ _ _

-- An unconditional player using ALLD against a reactive player using Tit-for-Tat.
example : introspectionDynamics 1 (1 / 2) 100 ![2, 1] (![0, 0, 0, 0], ![1, 0, 1, 0])
    (introspectionDynamics.memorySpace 2 ×ˢ introspectionDynamics.memorySpace 1)ᶜ = 0 :=
  introspectionDynamics_memorySpace_compl 1 (1 / 2) 100 ![2, 1]
    ⟨fun i => by fin_cases i <;> norm_num, rfl, rfl, rfl⟩
    ⟨fun i => by fin_cases i <;> norm_num, rfl, rfl⟩

example : introspectionDynamics.IsMemoryDynamics (Matrix.of fun _ _ => 1)
    (fun _ => ![1 / 3, 1 / 3, 1 / 3]) := by
  refine ⟨MathlibExt.Biology.Dynamics.Replicator.isSolution_const fun k => ?_, fun k => ?_, ?_⟩
  · fin_cases k <;>
      norm_num [MathlibExt.Biology.Dynamics.Replicator.meanFitness, introspectionDynamics.fitness,
        mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases k <;> norm_num
  · norm_num [Fin.sum_univ_three]

end DomainsTest.Biology.Ecology.IntrospectionDynamics
