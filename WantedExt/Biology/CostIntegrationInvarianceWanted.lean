/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Invariance of cost-integrated network metrics under monotone reweighting -/

@[expose] public section

namespace WantedExt.Biology.CostIntegrationInvarianceWanted

open scoped BigOperators

/-- Unordered node pairs `i < j` of a network on `n` nodes. The fixed
enumeration of these pairs breaks weight ties in `pairRank`. -/
abbrev NodePair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Number of unordered node pairs, `N_I = N_V (N_V - 1) / 2`. -/
def numPairs (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Fixed enumeration code of a node pair, used to break weight ties
deterministically in the thresholding map. -/
def pairCode (n : ℕ) (p : NodePair n) : ℕ :=
  p.val.1.val * n + p.val.2.val

/-- Off-diagonal association weight of the node pair `p`. -/
def pairWeight (n : ℕ) (W : Fin n → Fin n → ℝ) (p : NodePair n) : ℝ :=
  W p.val.1 p.val.2

/-- Percentile rank of the pair `p` among all pair weights: the number of pairs
with strictly larger weight, plus the number of pairs with equal weight that do
not come after `p` in the fixed pair ordering. Ranks range over `1, …, N_I`. -/
noncomputable def pairRank (n : ℕ) (W : Fin n → Fin n → ℝ) (p : NodePair n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : NodePair n => pairWeight n W p < pairWeight n W q)).card
    + (Finset.univ.filter (fun q : NodePair n =>
      pairWeight n W q = pairWeight n W p ∧ pairCode n q ≤ pairCode n p)).card

/-- Thresholding map `γ(W, k)`: the unweighted graph, as an edge set, whose edges
are the `t` node pairs of largest weight with ties broken by the fixed pair
ordering — equivalently, the pairs whose percentile rank is at most `t`, where
`t = k * N_I` counts the edges kept at cost level `k`. -/
noncomputable def thresholdEdges (n : ℕ) (W : Fin n → Fin n → ℝ) (t : ℕ) :
    Finset (NodePair n) := by
  classical
  exact Finset.univ.filter (fun p : NodePair n => pairRank n W p ≤ t)

/-- Cost-integrated metric `T_p(W) = ∑_{k ∈ Ω_K} T(γ(W, k)) p(k)` for a
topological metric `T` on unweighted graphs and a probability mass function `p`
on the cost domain. Cost levels `k ∈ Ω_K = {1/N_I, …, 1}` are indexed by
`t : Fin N_I` with `k = (t + 1) / N_I`. -/
noncomputable def costIntegrated (n : ℕ) (T : Finset (NodePair n) → ℝ)
    (W : Fin n → Fin n → ℝ) (p : PMF (Fin (numPairs n))) : ℝ :=
  ∑ t : Fin (numPairs n), T (thresholdEdges n W (t.val + 1)) * (p t).toReal

/-- Elementwise reweighting of the off-diagonal association weights by `h`;
the diagonal stays `0`. -/
def reweight (n : ℕ) (h : ℝ → ℝ) (W : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else h (W i j)

/-- **Cost-integrated network metrics are invariant under monotone reweighting
(Proposition 1).** Let `W` be the association matrix of a fully weighted
undirected network on `n ≥ 2` nodes, with `w_{ij} = w_{ji}` and `w_{ii} = 0`.
If `h : ℝ → ℝ` is strictly increasing and is applied elementwise to the
off-diagonal weights, then every cost-integrated metric agrees on `W` and
`h(W)`: `T_p(h(W)) = T_p(W)` for every topological metric `T` on unweighted
graphs and every probability mass function `p` on the cost domain `Ω_K`.
In particular this covers proportional weights `W' = cW` with `c > 0`
(`h = fun x => c * x`) and the increasing rescalings and shifts used to
standardize association weights into the unit interval.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, https://doi.org/10.1371/journal.pone.0021570,
PMCID: PMC3145634. -/
public theorem_wanted costIntegrated_reweight_invariant (n : ℕ) (hn : 2 ≤ n)
    (W : Fin n → Fin n → ℝ) (hSymm : ∀ i j, W i j = W j i)
    (hDiag : ∀ i, W i i = 0) (h : ℝ → ℝ) (hMono : StrictMono h)
    (T : Finset (NodePair n) → ℝ) (p : PMF (Fin (numPairs n))) :
    costIntegrated n T (reweight n h W) p = costIntegrated n T W p

end WantedExt.Biology.CostIntegrationInvarianceWanted
