/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.LemkeHowson
public import WantedExt.GameTheory.OptimisticHedgeWanted
import all WantedExt.GameTheory.OptimisticHedgeWanted

/-!
# Last-iterate convergence of optimistic multiplicative weights

In a two-player zero-sum game with a unique Nash equilibrium, optimistic multiplicative weights
(optimistic Hedge) from the uniform strategies, with a small constant step size that may change
once between two phases, converges in the last iterate to the equilibrium (Daskalakis and
Panageas). The statement is wanted; the module
`Cslib.GameTheory.MultiplicativeWeightsZeroSum` proves that plain multiplicative weights moves
away from interior equilibria instead.

The statement takes the entries of the matrix in `[0, 1]`, the costs of optimistic Hedge: adding a
constant to the matrix does not change the iterates, and scaling it rescales the step size. The
starting pair of optimistic Hedge depends on `η`, and tends to the uniform pair as `η → 0`.

## References

* C. Daskalakis and I. Panageas, "Last-Iterate Convergence: Zero-Sum Games and Constrained
  Min-Max Optimization", ITCS 2019, arXiv:1807.04252v5, Theorem 2.7.
-/

@[expose] public section

namespace WantedExt.GameTheory.OptimisticHedgeLastIterate

open Filter Topology Convexity
open MathlibExt.GameTheory.OptimisticHedge
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open MathlibExt.GameTheory.LemkeHowsonWanted (IsBimatrixNash)

/-- **Last-iterate convergence for optimistic Hedge with zero previous loss.** Let $A$ be a
matrix with entries in $[0,1]$ and nonempty finite row and column sets. At a pure profile
$(i,j)$ the row cost is $1-A_{ij}$ and the column cost is $A_{ij}$. Thus the row player
maximizes $x^\top A y$ and the column player minimizes it. Assume there is a unique Nash
equilibrium $(x^\star,y^\star)$, not necessarily fully mixed.

The target is the following: there is $\eta_0>0$ such that for every $0<\eta<\eta_0$ there
are a round $T\ge0$ and a rate $\eta'>0$ for which every run described below converges in
its last iterate to $(x^\star,y^\star)$. Through round $T$, both the profiles and the losses
agree with `optimisticHedge` at rate $\eta$, which starts with uniform play and zero previous
loss. From round $T$ onward, compute each action's expected cost against the current opposing
strategy. If its current and previous costs are $u$ and $v$, multiply its current weight by
$\exp(-\eta'(2u-v))$, then normalize each player's weights.

Source for comparison: Daskalakis and Panageas, *Last-Iterate Convergence: Zero-Sum Games
and Constrained Min-Max Optimization*, ITCS 2019, Theorems 1 and 5; see also
arXiv:1807.04252v5, Theorem 2.7. Their uniform initialization repeats the initial profile.
The source does not prove convergence for the initialization stated here: the zero previous
loss doubles the first loss in the exponent. Their extension to interior starting profiles
allows the permissible rate to depend on those profiles. -/
public theorem_wanted optimisticHedge_tendsto_of_unique (n : Fin 2 → ℕ) [∀ i, NeZero (n i)]
    (A : Fin (n 0) → Fin (n 1) → ℝ) (cost : Fin 2 → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1)
    (hrow : ∀ s, cost 0 s = 1 - A (s 0) (s 1)) (hcol : ∀ s, cost 1 s = A (s 0) (s 1))
    (xs : StdSimplex ℝ (Fin (n 0))) (ys : StdSimplex ℝ (Fin (n 1)))
    (hunique : ∀ x y, IsBimatrixNash A (fun i j => 1 - A i j) x y ↔ x = xs ∧ y = ys) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (hη : 0 < η), η < η₀ →
      ∃ (T : ℕ) (η' : ℝ), 0 < η' ∧
        ∀ (z : ℕ → ∀ i, Fin (n i) → ℝ) (ℓ : ℕ → ∀ i, Fin (n i) → ℝ),
          (∀ t, t ≤ T → z t = (❰optimisticHedge❱ 2 n cost hcost η hη).1.1 t ∧
            ℓ t = (❰optimisticHedge❱ 2 n cost hcost η hη).1.2 t) →
          (∀ t, T ≤ t → ∀ i, ℓ (t + 1) i = pureCost cost (z t) i ∧
            z (t + 1) i = expWeight (z t i) fun a => -η' * (2 * ℓ (t + 1) i a - ℓ t i a)) →
          Tendsto (fun t => (z t 0, z t 1)) atTop
            (𝓝 ((fun a => xs.weights a), fun b => ys.weights b))

end WantedExt.GameTheory.OptimisticHedgeLastIterate
