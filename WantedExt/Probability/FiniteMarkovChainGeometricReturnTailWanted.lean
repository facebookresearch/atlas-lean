/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.FiniteMarkovChain

public section

open MeasureTheory

namespace MathlibExt.Probability.FiniteMarkovChainGeometricReturnTail

universe u

/-- **Uniform geometric hitting and return tails for a finite irreducible chain.**
For a stochastic matrix on the finite nonempty state space `Fin (M + 1)`, positive-time
irreducibility gives `L ≥ 1` and `0 < ε < 1`, uniform over target states, probability
spaces, and starting laws. Every chain with this matrix, adapted to its filtration,
satisfies `μ(H > k * L) ≤ μ(R > k * L) ≤ (1 - ε)^k`. Both times are almost surely
finite and have finite second moments, expressed as extended nonnegative integrals.
Here `H = hittingAfter X {y} 0` and `R = hittingAfter X {y} 1`; a missing visit has
value infinity. When started at `y`, `H = 0` and `R` is the first positive-time return.

Source: Levin and Peres, with contributions by Wilmer, *Markov Chains and Mixing
Times*, second edition (2017), Lemma 1.13 and equations (1.17)–(1.18)
([source](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf)). The second-moment conclusion
follows by summing the tails with consecutive differences of squares. Levin and Peres, proof of
Lemma 1.13: "The definition of irreducibility implies that there exist an integer `r > 0` and a
real `ε > 0` with the following property: for any states `z, w ∈ 𝒳`, there exists a `j ≤ r`
with `P^j(z, w) > ε`." and, in (1.18), "Repeated application of (1.17) yields
`P_x{τ_y^+ > kr} ≤ (1 - ε)^k`." -/
theorem_wanted exists_uniform_geometric_return_tail
    {M : ℕ} (P : StochasticMatrix M) (hirr : P.IsIrreducible) :
    ∃ L : ℕ, ∃ ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ε < 1 ∧
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Fin (M + 1)) (ℱ : Filtration ℕ m) (y : Fin (M + 1)),
        FiniteMarkovChain.IsFiniteMarkovChain X P ℱ μ →
        let H := hittingAfter X {y} 0
        let R := hittingAfter X {y} 1
        (∀ k : ℕ,
          μ {ω | (k * L : WithTop ℕ) < H ω} ≤ μ {ω | (k * L : WithTop ℕ) < R ω} ∧
          μ {ω | (k * L : WithTop ℕ) < R ω} ≤ ENNReal.ofReal ((1 - ε) ^ k)) ∧
        (∀ᵐ ω ∂μ, H ω < ⊤) ∧
        (∀ᵐ ω ∂μ, R ω < ⊤) ∧
        (∫⁻ ω, (ENat.toENNReal (H ω)) ^ 2 ∂μ) < ⊤ ∧
        (∫⁻ ω, (ENat.toENNReal (R ω)) ^ 2 ∂μ) < ⊤

end MathlibExt.Probability.FiniteMarkovChainGeometricReturnTail
