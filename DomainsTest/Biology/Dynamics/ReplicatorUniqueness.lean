/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReplicatorUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the uniqueness of replicator solutions

For the matrix game `A = [[1, 1], [0, 0]]`, the replicator equation on the simplex reads
`x₀' = x₀ (1 - x₀)`, and `x(t) = (eᵗ / (1 + eᵗ), 1 / (1 + eᵗ))` solves it on `[0, ∞)`. By
`Domains.Biology.Dynamics.Replicator.eq_of_initial`, every solution on `[0, ∞)` starting at
`(1/2, 1/2)` is this one at every time `t ≥ 0`.
-/

open Matrix
open MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.Dynamics.ReplicatorUniqueness

-- The logistic solution of the replicator equation of `A = [[1, 1], [0, 0]]`.
private lemma isSolution_logistic :
    Replicator.IsSolution (fun z => !![(1 : ℝ), 1; 0, 0] *ᵥ z)
      fun t => ![Real.exp t / (1 + Real.exp t), 1 / (1 + Real.exp t)] := by
  refine ⟨fun i t _ => ?_⟩
  have hpos : 0 < 1 + Real.exp t := by positivity
  fin_cases i
  · refine ((Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1)
      hpos.ne').congr_deriv ?_
    simp [Replicator.meanFitness, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · refine ((hasDerivAt_const t (1 : ℝ)).div ((Real.hasDerivAt_exp t).const_add 1)
      hpos.ne').congr_deriv ?_
    simp [Replicator.meanFitness, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

example (x : ℝ → Fin 2 → ℝ) (hx : Replicator.IsSolution (fun z => !![(1 : ℝ), 1; 0, 0] *ᵥ z) x)
    (hx0 : x 0 = ![1 / 2, 1 / 2]) (t : ℝ) (ht : 0 ≤ t) :
    x t = ![Real.exp t / (1 + Real.exp t), 1 / (1 + Real.exp t)] :=
  Domains.Biology.Dynamics.Replicator.eq_of_initial
    (Domains.Biology.Dynamics.Replicator.contDiff_mulVec_fitness _) hx isSolution_logistic
    (by rw [hx0]; ext i; fin_cases i <;> norm_num) ht

end DomainsTest.Biology.Dynamics.ReplicatorUniqueness
