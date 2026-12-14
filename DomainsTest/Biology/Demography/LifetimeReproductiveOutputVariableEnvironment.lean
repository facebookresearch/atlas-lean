/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the moments of reproductive output in variable environments

Two stages, living (`0`) and dead (`1`), and a periodic environment alternating between a good
state `0`, where the living survive with probability `1/2`, and a bad state `1`, where they die.
Each transition out of the living stage pays `1`. In the joint chain built with the
vec-permutation matrix, the living move from the good to the bad state with probability `1/2`,
the joint transition matrix is column-stochastic, and the joint reward moments are those of the
current environment.
-/

namespace DomainsTest.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment

open MeasureTheory Domains.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment
open scoped Kronecker Matrix

noncomputable section

-- The life cycle in each environment.
def Penv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun e =>
  if e = 0 then !![1 / 2, 0; 1 / 2, 1] else !![0, 0; 1, 1]

-- Rewards: `1` out of the living stage, `0` out of the dead one, in every environment.
def qenv : Fin 2 → Fin 2 → Fin 2 → Measure ℝ := fun _ _ j =>
  Measure.dirac (if j = 0 then 1 else 0)

instance (e i j : Fin 2) : IsProbabilityMeasure (qenv e i j) := by
  unfold qenv
  infer_instance

-- The periodic environment.
def Menv : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem Penv_col (e : Fin 2) : Penv e ∈ Matrix.colStochastic ℝ (Fin 2) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩ <;>
    fin_cases e <;> fin_cases j <;> try fin_cases i
  all_goals norm_num [Penv, Fin.sum_univ_two]

theorem Menv_col : Menv ∈ Matrix.colStochastic ℝ (Fin 2) := by
  refine Matrix.mem_colStochastic_iff_sum.2 ⟨fun i j => ?_, fun j => ?_⟩ <;>
    fin_cases j <;> try fin_cases i
  all_goals norm_num [Menv, Fin.sum_univ_two]

theorem qenv_int (k : ℕ) (e i j : Fin 2) : Integrable (fun r : ℝ => r ^ k) (qenv e i j) :=
  integrable_dirac (by simp)

-- The vec-permutation matrix and the joint transition matrix.
def K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := ∑ i : Fin 2, ∑ e : Fin 2,
  (Matrix.single i e (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
    (Matrix.single i e (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ

def Pjoint : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Menv * K *
    (∑ e : Fin 2, (Matrix.single e e (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Penv e) * K.transpose

-- The living move from the good to the bad state with probability `1/2`,
example : Pjoint (0, 1) (0, 0) = 1 / 2 := by
  have h := variable_environment_moment_recursions Penv qenv Penv_col qenv_int Menv Menv_col
  dsimp only at h
  exact (h.1 (0, 1) (0, 0)).trans (by norm_num [Menv, Penv])

-- and the joint transition matrix is column-stochastic.
example : Pjoint ∈ Matrix.colStochastic ℝ (Fin 2 × Fin 2) := by
  have h := variable_environment_moment_recursions Penv qenv Penv_col qenv_int Menv Menv_col
  dsimp only at h
  exact h.2.1

end

end DomainsTest.Biology.Demography.LifetimeReproductiveOutputVariableEnvironment
