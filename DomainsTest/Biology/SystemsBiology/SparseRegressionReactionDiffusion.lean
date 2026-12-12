/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.SparseRegressionReactionDiffusion
import Mathlib.Analysis.Calculus.Deriv.Abs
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
  simp [HasSampledPartials]

-- The time cusp passes the totalized identity with zero coefficients, but is not a PDE fit.
example : SampledDerivativeIdentity (fun _ : Unit => 0) (fun _ : Unit => 0)
      (fun _ t => |t|) 0 ∧
    ¬ FitsSampledEquation (fun _ : Unit => 0) (fun _ : Unit => 0) (fun _ t => |t|) 0 := by
  refine ⟨?_, fun h => not_differentiableAt_abs_zero (h.1 ((), ())).1⟩
  intro ij
  simp [deriv_abs_zero]

-- A spatial cusp is excluded even when all transport coefficients vanish.
example : ¬ FitsSampledEquation (fun _ : Unit => 0) (fun _ : Unit => 0)
    (fun x _ => |x|) 0 := fun h => not_differentiableAt_abs_zero (h.1 ((), ())).2.1.self_of_nhds

-- Failure arbitrarily close to a sample rules out a fit; failure at the sample is not needed.
example {I J : Type*} (x : I → ℝ) (t : J → ℝ) (u : ℝ → ℝ → ℝ) (i : I) (j : J)
    (hbad : ∀ ε > 0, ∃ y, dist y (x i) < ε ∧ ¬ DifferentiableAt ℝ (fun z => u z (t j)) y)
    (ξ : Fin 10 → ℝ) : ¬ FitsSampledEquation x t u ξ := by
  intro hfit
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hfit.1 (i, j)).2.1
  obtain ⟨y, hy, hnot⟩ := hbad ε hε
  exact hnot (hball hy)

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

-- On the rank-one designs below this is the minimum-norm least-squares estimator
-- Xᵀy / ‖X‖²_F. Lean's division by zero returns the zero fit on a zero design.
private noncomputable def rankOneFit {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) (y : Fin m → ℝ)
    (j : Fin k) : ℝ := (X.col j ⬝ᵥ y) / (∑ l, X.col l ⬝ᵥ X.col l)

-- Removing the only curvature column takes the residual from 20 to 21. Equality at 5% counts.
example : (1 : Fin 10) ∈ prunedSupport (m := 3) 0 0 ![0, 0, 1] ![4, 2, 1] rankOneFit := by
  norm_num [prunedSupport, rankOneFit, rss_eq_sum, candidateLibrary, mulVec, dotProduct,
    Matrix.col, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_succ]

-- At u=1 the density and squared-density columns coincide. The full fit gives each 1/2;
-- deleting the density column and refitting gives the other 1, keeping zero residual.
-- Simply zeroing the density coefficient would give a positive residual and retain it.
example : (2 : Fin 10) ∉ prunedSupport (m := 1) ![1] 0 0 ![1] rankOneFit := by
  norm_num [prunedSupport, rankOneFit, rss_eq_sum, candidateLibrary, mulVec, dotProduct,
    Matrix.col, Matrix.submatrix, Fin.succAbove, Fin.sum_univ_succ]

-- With no observations, deletion cannot increase the residual for any estimator.
example (estimate : {k : ℕ} → Matrix (Fin 0) (Fin k) ℝ → (Fin 0 → ℝ) → Fin k → ℝ) :
    prunedSupport (m := 0) 0 0 0 0 estimate = ∅ := by
  classical
  ext j
  simp [prunedSupport, rss_eq_sum]
