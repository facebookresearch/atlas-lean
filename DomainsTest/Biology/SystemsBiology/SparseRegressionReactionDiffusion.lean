/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.SparseRegressionReactionDiffusion
import Mathlib.Tactic.NormNum

/-! # Tests for the reaction–diffusion design, flux constraints and exact fit -/

open Biology.ReactionDiffusion Matrix Cslib.MachineLearning.LeastSquares

-- Distinct entries expose column-order errors, not just an incorrect overall sum.
example : candidateLibrary (fun _ : Unit => 2) (fun _ => 3) (fun _ => 5) () =
    ![3, 5, 2, 4, 6, 12, 10, 20, 9, 18] := by
  norm_num [candidateLibrary]

-- The normalized carrying-capacity equilibrium fits at every grid point, for any two rates.
example {I J : Type*} (x : I → ℝ) (t : J → ℝ) (D r : ℝ) :
    FitsSampledEquation x t (fun _ _ => 1) ![0, D, r, -r, 0, 0, 0, 0, 0, 0] := by
  rw [fitsSampledEquation_fisherKPP_iff]
  simp

-- Keeping the pair p² and uq with different nonzero coefficients does not give flux form.
example : ¬ ∃ a b c : ℝ, ∀ u p q : ℝ,
    0*q + 1*p^2 + 2*u*q + 0*u*p^2 + 0*u^2*q =
      (a + b*u + c*u^2)*q + (b + 2*c*u)*p^2 := by
  rw [transport_eq_quadraticFlux_iff]
  norm_num

-- Even exact data at the zero equilibrium cannot distinguish two diffusion parameters.
example : ![(0 : ℝ), 0] ≠ ![0, 1] ∧
    rss (fisherKPPLibrary (fun _ : Fin 1 => 0) 0) 0 ![0, 0] = 0 ∧
    rss (fisherKPPLibrary (fun _ : Fin 1 => 0) 0) 0 ![0, 1] = 0 := by
  refine ⟨fun h => ?_, fisherKPP_zero_residual (fun i => by simp),
    fisherKPP_zero_residual (fun i => by simp)⟩
  have he := congrFun h 1
  norm_num at he

-- Removing the only curvature column takes the sum of squares from 20 to 21. All nine
-- reduced columns vanish, so the zero refit is optimal and equality at five percent counts.
example : (1 : Fin 10) ∈ prunedSupport (m := 3) 0 0 ![0, 0, 1] ![4, 2, 1]
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0] (fun _ => 0) := by
  norm_num [prunedSupport, rss_eq_sum, candidateLibrary, mulVec, dotProduct, Fin.sum_univ_succ]

-- At a zero baseline, deleting a term whose contribution is zero is not a residual increase.
example (ξ : Fin 10 → ℝ) (refit : Fin 10 → Fin 9 → ℝ) :
    prunedSupport (m := 0) 0 0 0 0 ξ refit = ∅ := by
  classical
  ext j
  simp [prunedSupport, rss_eq_sum]
