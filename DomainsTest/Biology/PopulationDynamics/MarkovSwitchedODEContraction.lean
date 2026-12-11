/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MarkovSwitchedODEContraction
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Boundary and sign checks for contraction in a switching environment -/

open MarkovSwitchedODE ProbabilityTheory MeasureTheory Set
open scoped Matrix NNReal

-- Both signs of a constant drift are allowed, and the norm bound is sharp.
example (b x : ℝ) : IsTrajectory (fun (_ : Unit) (u : ℝ) => b * u) (fun _ => ()) x
    (fun t => Real.exp (b * t) * x) := by
  refine ⟨by simp, (by fun_prop), fun t _ => ?_⟩
  convert ((((hasDerivAt_id t).const_mul b).exp).mul_const x).hasDerivWithinAt using 1 <;>
    simp [mul_comm, mul_assoc, mul_left_comm]

-- No potential means unit mass even with nontrivial switching.
example {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsRateMatrix Q) (i : Fin n) (t : ℝ≥0) :
    (ctmcTransition Q t *ᵥ 1) i = 1 := by
  have h := feynmanKac hQ i (fun _ => 0) t
  simpa using h.symm

-- A constant killing rate of either sign gives the scalar exponential for every initial state.
example {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsRateMatrix Q) (i : Fin n)
    (c : ℝ) (t : ℝ≥0) :
    (ctmcTransition (Q + Matrix.diagonal (fun _ => -c)) t *ᵥ 1) i = Real.exp (-(c * t)) := by
  simpa [mul_comm, smul_eq_mul] using (feynmanKac hQ i (fun _ => -c) t).symm

-- Unit-rate symmetric switching has invariant weights (1/2,1/2). For these two rates
-- the average is positive, but the order-two tilt has eigenvalue 1 with eigenvector (1,4).
example : let Q : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]
    let ρ : Fin 2 → ℝ := ![1, -(7 / 8)]
    let ν : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ν ᵥ* Q = 0 ∧ 0 < ν ⬝ᵥ ρ ∧ ¬(Q + Matrix.diagonal (fun i => -2 * ρ i)).IsHurwitz := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · intro h
    let v : Fin 2 → ℝ := ![1, 4]
    have hv : v ≠ 0 := fun hz => by simpa [v] using congrFun hz 0
    have he : (!![-1, 1; 1, -1] + Matrix.diagonal (fun i => -2 * (![1, -(7 / 8)] : Fin 2 → ℝ) i))
        *ᵥ v = (1 : ℝ) • v := by
      ext i; fin_cases i <;> norm_num [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
    have hn := h _ (MetaMathlibExt.Matrix.mem_spectrum_of_mulVec_eq_smul hv he)
    norm_num at hn
