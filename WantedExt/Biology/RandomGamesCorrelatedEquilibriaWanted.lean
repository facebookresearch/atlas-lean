/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.RandomGamesCorrelatedEquilibria

/-!
# The expected number of internal equilibria with correlated payoffs
-/

@[expose] public section

open MeasureTheory RandomPolynomial Set
open EvolutionaryGame.CorrelatedPayoffs

namespace EvolutionaryGame.CorrelatedPayoffs

/-- **Expected number of internal equilibria.** In a symmetric two-strategy game with `m+2`
players and `n=m+1` co-players, let the payoff differences have the jointly Gaussian law `μ`
with zero means, unit variances and common off-diagonal covariance `0 ≤ r ≤ 1`. Count the distinct
positive roots of `∑ₖ βₖ choose(n,k) yᵏ` (internal frequencies are `y/(1+y)`). The count is
integrable and its expectation is twice the integral on `(0,1)` of the positive-ray integrable
function `f(t)=√(∂ₓ∂ᵧ log K(x,y)|ₓ₌ᵧ₌ₜ)/π`, where
`K(x,y)=(1-r)∑ₖ choose(n,k)²(xy)ᵏ+r(1+x)ⁿ(1+y)ⁿ`. The zero polynomial is assigned count zero
on a null event. This includes both independent differences and perfect correlation.

Sources:
M. H. Duong, H. M. Tran and T. A. Han, *On the Expected Number of Internal Equilibria
in Random Evolutionary Games with Correlated Payoff Matrix*, Dynamic Games and Applications 9
(2019), 458–485, https://doi.org/10.1007/s13235-018-0276-4; arXiv:1708.01672v3, Lemma 3.1
(7), (9)–(11), and Theorem 3.2 (15). -/
public theorem_wanted expected_internalCount_eq_twice_integral (m : ℕ) (r : ℝ) (hr : r ∈ Icc 0 1) :
    let n := m + 1
    let μ := payoffLaw n r
    let N := fun b : EuclideanSpace ℝ (Fin (n + 1)) ↦ (internalCount n (fun i ↦ b i) : ℝ)
    let f := edelmanKostlanDensity (gameKernel n r)
    Integrable N μ ∧ IntegrableOn f (Ioi 0) ∧ (∫ b, N b ∂μ) = 2 * ∫ t in Ioo 0 1, f t

end EvolutionaryGame.CorrelatedPayoffs
