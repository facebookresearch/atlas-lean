/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SteadyStateSDPCertificates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReactionNetworkTest

open Matrix ReactionNetwork

noncomputable section

-- A selected higher monomial can involve both the concentration and the uncertain rate.
example : stateParameterMonomials (fun _ : Fin 1 => fun _ : Fin 1 => 2)
    (fun _ => fun _ : Fin 1 => 1) ![2] ![3] 1 = 12 := by
  norm_num [stateParameterMonomials, Fin.sum_univ_one, Fin.prod_univ_one]

-- For one zero-order inflow the lift is (1,p); zᵀQz = p, and the two bounding rows
-- give p - 1 and 2 - p. The positive certificate excludes the entire closed rate box.
private def inflow : {M : Matrix (Fin 2) (Fin 2) ℝ // M.IsSymm} :=
  ⟨!![0, 1 / 2; 1 / 2, 0], by
    apply IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

private def rateBounds : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, -1]

private theorem inflowCertificate : QuadraticLiftDualFeasible (fun _ : Fin 1 => inflow.val)
    rateBounds (Pi.single 0 1) ![1, 0] 0 0 (fun _ => -2) 2 := by
  refine ⟨?_, isSymm_zero, by simp, PosSemidef.zero, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [inflow, rateBounds, vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_one,
        Fin.sum_univ_two, transpose_apply, Pi.single_apply, smul_eq_mul]

example : ¬ ∃ x ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∃ p ∈ Set.Icc (1 : Fin 1 → ℝ) 2,
    (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun j => p j * ∏ i, x i ^ (0 : ℕ)) = 0 := by
  refine (noSteadyState_of_positiveSDPCertificate (k := 1) 1 (fun _ _ => 0) 0 1 1 2
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => inflow) rateBounds ?_ ?_
    _ _ _ _ _ inflowCertificate (by norm_num)).2
  · intro x p i
    rw [Matrix.one_mulVec]
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [stateParameterMonomials, inflow, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · intro x _ p hp j
    have hlo : 1 ≤ p 0 := hp.1 0
    have hhi : p 0 ≤ 2 := hp.2 0
    fin_cases j <;>
      simp [stateParameterMonomials, rateBounds, mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

end

end ReactionNetworkTest
