/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MarkovSwitchedODEContraction

/-! # Boundary and sign checks for contraction in a switching environment -/

open MarkovSwitchedODE ProbabilityTheory MeasureTheory Set
open scoped Matrix NNReal

-- Both signs of a constant drift are allowed, and the norm bound is sharp.
example (b x : ℝ) : IsTrajectory (fun (_ : Unit) (u : ℝ) => b * u) (fun _ => ()) x
    (fun t => Real.exp (b * t) * x) := by
  refine ⟨by simp, (by fun_prop), fun t _ => ?_⟩
  convert ((((hasDerivAt_id t).const_mul b).exp).mul_const x).hasDerivWithinAt using 1 <;>
    simp <;> ring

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
