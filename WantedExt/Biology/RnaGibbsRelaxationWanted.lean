/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.RnaGibbsSampler

@[expose] public section

namespace WantedExt.Biology.RnaGibbsRelaxationWanted

open Finset Filter

/-- **Polynomial relaxation and mixing for the RNA two-Motzkin Gibbs sampler.**
For every fixed `α, β`, the relaxation time is `O(m^7)`, the state space has size at most
`4^m`, and each Gibbs mass is at least `exp (-2 (|α| + |β|) m) / |Ω|`. The chain is stochastic,
lazy, irreducible, reversible, and stationary for the Gibbs law. For `0 < ε < 1`, its actual
total-variation mixing time satisfies the spectral-gap logarithmic bound and the resulting
polynomial bound, uniformly in `m` and with constants depending only on `α, β`.

Discrete time requires a ceiling in the mixing bound. The nontrivial spectral and mixing
claims use `m ≥ 1`; length zero has a single state and the imported gap convention is zero.
Positions are selected uniformly from all positions (adjacent starts for pair moves), with
independent position choices for the vertical swap; ineligible selections hold.

Sources: A. Kirkpatrick and K. Patton, "Markov Chain-based Sampling for Exploring RNA Secondary
Structure under the Nearest Neighbor Thermodynamic Model" (2020), Sections 2–3 and Theorem 4.5,
https://doi.org/10.48550/arXiv.2004.01089; published with P. Tetali and C. Mitchell in
Mathematical and Computational Applications 25 (2020) 67, https://doi.org/10.3390/mca25040067. -/
public theorem_wanted relaxationTime_isBigO (α β : ℝ) :
    (∀ m : ℕ, Fintype.card (Path m) ≤ 4 ^ m ∧
      ∀ x : Path m, Real.exp (-(2 * (|α| + |β|)) * m) /
        Fintype.card (Path m) ≤ gibbs α β m x) ∧
    (∀ m : ℕ, (∀ x y, 0 ≤ transition α β m x y) ∧
      (∀ x, ∑ y, transition α β m x y = 1) ∧
      (∀ x, (1 / 2 : ℝ) ≤ transition α β m x x) ∧
      (∀ x y : Path m, ∃ t : ℕ, 0 < (transition α β m ^ t) x y) ∧
      ProbabilityTheory.IsDetailedBalance (gibbs α β m) (transition α β m) ∧
      (∀ y, ∑ x, gibbs α β m x * transition α β m x y = gibbs α β m y)) ∧
    Asymptotics.IsBigO atTop (relaxationTime α β) (fun m : ℕ => (m : ℝ) ^ 7) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      0 < gap α β m ∧ relaxationTime α β m ≤ C * (m : ℝ) ^ 7 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∃ t : ℕ, MixedAfter α β m t ε) ∧
        mixingTime α β m ε ≤
          ⌈relaxationTime α β m * Real.log (1 / (piMin α β m * ε))⌉₊ ∧
        mixingTime α β m ε ≤
          ⌈C * (m : ℝ) ^ 7 *
            ((2 * (|α| + |β|) + Real.log 4) * m + Real.log (1 / ε))⌉₊

end WantedExt.Biology.RnaGibbsRelaxationWanted
