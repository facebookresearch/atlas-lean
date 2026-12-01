/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.LinearProgrammingCentralPath
public import WantedExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted

open Matrix
open MathlibExt.Analysis.CentralPathCurvatureIntegralOWR783Problem004Wanted
open MathlibExt.Analysis.LPBarrier

namespace MathlibExt.Analysis.LinearProgrammingCentralPathWanted

/-- Let `A` have full row rank and let the primal and dual linear programs have strictly feasible
points, as expressed by `StandingAssumptions`. For each `μ > 0`, the barrier objective
`cᵀx - μ ∑ j, log (x j)` has a unique minimizer on the positive feasible set, and the central-path
equations `Ax = b`, `Aᵀy + s = c`, `x > 0`, `s > 0`, `xⱼsⱼ = μ` have a unique solution. Its primal
coordinate is that same minimizer and its slack is `sⱼ = μ/xⱼ`.

Source: D. P. Williamson et al., ORIE 6300, lecture 22, Theorem 1. This statement does not assert
complexity bounds for a path-following algorithm. -/
public theorem_wanted existsUnique_centralPath {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (h : StandingAssumptions A b c) (μ : ℝ) (hμ : 0 < μ) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ),
      x ∈ positiveFeasible A b ∧
      IsMinOn (objective c μ) (positiveFeasible A b) x ∧
      (∀ z ∈ positiveFeasible A b, IsMinOn (objective c μ) (positiveFeasible A b) z → z = x) ∧
      IsCentralPathPoint A b c μ x y s ∧
      (∀ x' y' s', IsCentralPathPoint A b c μ x' y' s' → x' = x ∧ y' = y ∧ s' = s) ∧
      ∀ j, s j = μ / x j

end MathlibExt.Analysis.LinearProgrammingCentralPathWanted
