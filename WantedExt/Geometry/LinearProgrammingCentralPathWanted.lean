/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.LinearProgrammingCentralPath

/-!
# Existence and uniqueness of the linear-programming central path
-/

open MathlibExt.Analysis.LPBarrier

namespace MathlibExt.Geometry.LinearProgrammingCentralPathWanted

/-- For the finite-dimensional linear program `min cᵀx` subject to `Ax = b`, `x ≥ 0`, assume
that `A` has full row rank and that both the primal and dual have strictly feasible points,
as expressed by `StandingAssumptions`. For every `ν > 0`, the logarithmic barrier
`cᵀx - ν ∑ j, log (x j)` has a unique minimizer on `positiveFeasible A b`. That minimizer is
the primal coordinate of the unique solution of `Ax = b`, `Aᵀy + s = c`, `x, s > 0`,
`x j * s j = ν` for all `j`; its slack is `s j = ν / x j`, and full row rank determines `y`.
The natural-number dimensions and `Fin` indices express the source's finite-dimensional setting.

Source: D. P. Williamson et al., ORIE 6300 Mathematical Programming I, Cornell University,
lecture 22, Theorem 1, https://people.orie.cornell.edu/dpw/orie6300/Lectures/lec22.pdf. -/
public theorem_wanted existsUnique_centralPath {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (h : StandingAssumptions A b c) (ν : ℝ) (hν : 0 < ν) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ),
      x ∈ positiveFeasible A b ∧
      IsMinOn (objective c ν) (positiveFeasible A b) x ∧
      (∀ z ∈ positiveFeasible A b, IsMinOn (objective c ν) (positiveFeasible A b) z → z = x) ∧
      IsCentralPathPoint A b c ν x y s ∧
      (∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ) (s' : Fin n → ℝ),
        IsCentralPathPoint A b c ν x' y' s' → x' = x ∧ y' = y ∧ s' = s) ∧
      ∀ j, s j = ν / x j

end MathlibExt.Geometry.LinearProgrammingCentralPathWanted
