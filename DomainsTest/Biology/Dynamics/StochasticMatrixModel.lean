/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticMatrixModel

/-!
# Tests for stochastic density-dependent matrix population models

The recursions of the trajectory and of the fixed-density product, and a one-class population
whose projection matrix is the constant `2`: it doubles at every step. A zero projection matrix
makes the product zero, whose log-norm is `-∞`.
-/

namespace Domains.Biology.Dynamics.StochasticMatrixModel

open scoped Matrix

example (ξ : ℕ → Unit → Unit) (ω : Unit) :
    traj (fun _ _ => !![(2 : ℝ)]) ξ ![1] 2 ω = ![4] := by
  ext i
  fin_cases i
  simp [traj, Matrix.mulVec, dotProduct]
  norm_num

example (ξ : ℕ → Unit → Unit) (ω : Unit) :
    matProduct (fun _ _ => !![(2 : ℝ)]) ξ ![1] 2 ω = !![4] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [matProduct]
  norm_num

example (ξ : ℕ → Unit → Unit) (ω : Unit) (x : Fin 1 → ℝ) (t : ℕ) :
    traj (fun _ _ => !![(2 : ℝ)]) ξ x t ω = matProduct (fun _ _ => !![(2 : ℝ)]) ξ x t ω *ᵥ x :=
  traj_eq_matProduct_mulVec (fun _ => !![(2 : ℝ)]) ξ x t ω

attribute [local instance] Matrix.linftyOpNormedAddCommGroup in
example (ξ : ℕ → Unit → Unit) (ω : Unit) (x : Fin 1 → ℝ) :
    logNormMatProduct (fun _ _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) ξ x 1 ω = ⊥ := by
  simp [logNormMatProduct, matProduct]

end Domains.Biology.Dynamics.StochasticMatrixModel
