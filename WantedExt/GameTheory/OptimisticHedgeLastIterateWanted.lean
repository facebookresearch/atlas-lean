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

/-- **Last-iterate convergence of optimistic multiplicative weights in zero-sum games.** Let
`A` be a matrix with entries in `[0, 1]` on `n 0 ≥ 1` rows and `n 1 ≥ 1` columns, and view it as
the two-player constant-sum game in which the row player maximizes `xᵀ A y` and the column
player minimizes it: in the cost form of optimistic Hedge, the row player's cost at a pure
profile `s` is `1 - A (s 0) (s 1)` and the column player's cost is `A (s 0) (s 1)`. Assume the
game has a unique Nash equilibrium `(x*, y*)` (`IsBimatrixNash A (1 - A) x* y*`, with payoffs
`1 - cost`), not necessarily fully mixed. Then there is `η₀ > 0` such that for every step size
`η ∈ (0, η₀)` there are a round `T` and a second step size `η' > 0` for which the following
two-phase run converges to `(x*, y*)`: up to round `T` the players run optimistic Hedge with step
size `η` from the uniform strategies (`optimisticHedge`), and from round `T` on they continue the
same optimistic update, with the previous round's loss as the prediction, with step size `η'`.

Daskalakis and Panageas state the theorem for `min_y max_x xᵀ A y` with a unique solution, and a
step size "sufficiently small (depends on n, m, A)" that is "constant, i.e., does not vanish with
time"; they add that OMWU "has two phases ... where the stepsize is constant but it might change
when we move from phase one to phase two", and in the proof the step size changes from `η` to an
"appropriate choice of `η'`" once the first phase has reached the round `T`. The first version of
the article (arXiv:1807.04252v1) states the theorem with one constant step size throughout.

The source does not prove the convergence of this run. Optimistic Hedge starts its previous
losses at zero, so its first update uses twice the first loss, where Daskalakis and Panageas
start from `x⁰ = x¹` uniform; from the second round on both follow the same optimistic update.
Their footnote 5 says that their proof also works if the two starting points are in the interior,
"however the choice of η depends on the initial distributions as well and not only on n, m,
A".

Source: C. Daskalakis and I. Panageas, "Last-Iterate Convergence: Zero-Sum Games and
Constrained Min-Max Optimization", ITCS 2019, arXiv:1807.04252v5 (the version read):
Theorem 2.7, the remark after it and its proof in Sect. 3, for the run from `x⁰ = x¹` uniform,
and footnote 5 for starting points in the interior. -/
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
