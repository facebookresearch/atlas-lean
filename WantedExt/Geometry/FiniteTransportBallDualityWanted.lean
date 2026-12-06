/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Bounds.Basic
public import MathlibExt.Analysis.Convex.LinearProgrammingDuality
public import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

@[expose] public section

namespace WantedExt.Geometry.FiniteTransportBallDualityWanted

open scoped BigOperators

/-- Finite transport-ball distributional robustness: the primal maximum and dual minimum
are attained at a common value. This is an unproved claim, specializing
`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality`.
Column sums are unrestricted, and row potentials are arbitrary reals. Zero nominal weights
and zero radius are allowed; costs need not be symmetric or satisfy the triangle inequality.
The normalization excludes empty support. Continuous support is outside this statement.
Source: A. Schrijver, *A Course in Combinatorial Optimization* (2017), §2.4,
Theorem 2.6 and Corollary 2.6a. -/
private theorem_wanted finiteTransportBallDuality {ι : Type*} [Fintype ι]
    (p ℓ : ι → ℝ) (d : ι → ι → ℝ) (ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1)
    (hd : ∀ i j, 0 ≤ d i j) (hdiag : ∀ i, d i i = 0) (hε : 0 ≤ ε) :
    ∃ v : ℝ,
      IsGreatest {w : ℝ | ∃ π : ι → ι → ℝ, (∀ i j, 0 ≤ π i j) ∧
        (∀ i, ∑ j, π i j = p i) ∧ (∑ i, ∑ j, d i j * π i j) ≤ ε ∧
        w = ∑ i, ∑ j, π i j * ℓ j} v ∧
      IsLeast {w : ℝ | ∃ (γ : ℝ) (s : ι → ℝ), 0 ≤ γ ∧
        (∀ i j, ℓ j - γ * d i j ≤ s i) ∧ w = γ * ε + ∑ i, p i * s i} v

end WantedExt.Geometry.FiniteTransportBallDualityWanted
