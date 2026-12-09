/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Invariance of cost-integrated network metrics under monotone reweighting

Unordered node pairs, pair codes, weights and ranks, the thresholding map keeping
the pairs of largest weight, cost-integrated metrics and the reweighting of
association matrices, with the proof that every cost-integrated metric is
invariant under strictly increasing reweighting.

Source: C. E. Ginestet, T. E. Nichols, E. T. Bullmore and A. Simmons,
"Brain network analysis: separating cost from topology using cost-integration",
PLoS ONE 6(7) (2011), e21570, https://doi.org/10.1371/journal.pone.0021570,
PMCID: PMC3145634.
-/

@[expose] public section

namespace WantedExt.Biology.CostIntegrationInvarianceWanted

open scoped BigOperators

/-- The unordered node pairs `(i, j)` with `i < j` of a network on `n` nodes. -/
abbrev NodePair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Number of unordered node pairs, `N_I = N_V (N_V - 1) / 2`. -/
def numPairs (n : ℕ) : ℕ := n * (n - 1) / 2

/-- The code `i · n + j` of the node pair `(i, j)`; it orders the pairs lexicographically and
breaks weight ties in the thresholding map. -/
def pairCode (n : ℕ) (p : NodePair n) : ℕ :=
  p.val.1.val * n + p.val.2.val

/-- The weight `W_{ij}` of the node pair `(i, j)`. -/
def pairWeight (n : ℕ) (W : Fin n → Fin n → ℝ) (p : NodePair n) : ℝ :=
  W p.val.1 p.val.2

/-- The rank of the pair `p`: the number of pairs `q` with `W_q > W_p`, plus the number of pairs
`q` with `W_q = W_p` and `code(q) ≤ code(p)`, where `code(i, j) = i · n + j`. -/
noncomputable def pairRank (n : ℕ) (W : Fin n → Fin n → ℝ) (p : NodePair n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun q : NodePair n => pairWeight n W p < pairWeight n W q)).card
    + (Finset.univ.filter (fun q : NodePair n =>
      pairWeight n W q = pairWeight n W p ∧ pairCode n q ≤ pairCode n p)).card

/-- The thresholding map `γ(W, t)` for a count `t`: the unweighted graph, as an edge set, whose
edges are the node pairs of rank at most `t`, that is the `t` pairs of largest weight (for
`t ≤ N_I`), ties broken by the pair code `i · n + j`. -/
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

/-- The reweighting of `W` by `h`: the entry `(i, j)` is `h(W_{ij})` for `i ≠ j` and `0` for
`i = j`. -/
def reweight (n : ℕ) (h : ℝ → ℝ) (W : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => if i = j then 0 else h (W i j)

private theorem pairWeight_reweight (n : ℕ) (h : ℝ → ℝ) (W : Fin n → Fin n → ℝ)
    (p : NodePair n) :
    pairWeight n (reweight n h W) p = h (pairWeight n W p) := by
  have hne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  simp only [pairWeight, reweight, ite_eq_right hne]

private theorem pairRank_reweight (n : ℕ) (W : Fin n → Fin n → ℝ) (h : ℝ → ℝ)
    (hMono : StrictMono h) (p : NodePair n) :
    pairRank n (reweight n h W) p = pairRank n W p := by
  have hw : ∀ q : NodePair n,
      pairWeight n (reweight n h W) q = h (pairWeight n W q) :=
    fun q => pairWeight_reweight n h W q
  unfold pairRank
  congr 1
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hw p, hw q]
    exact hMono.lt_iff_lt
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hw q, hw p]
    exact and_congr hMono.injective.eq_iff Iff.rfl

private theorem thresholdEdges_reweight (n : ℕ) (W : Fin n → Fin n → ℝ)
    (h : ℝ → ℝ) (hMono : StrictMono h) (t : ℕ) :
    thresholdEdges n (reweight n h W) t = thresholdEdges n W t := by
  have hrank : ∀ p : NodePair n,
      pairRank n (reweight n h W) p = pairRank n W p :=
    fun p => pairRank_reweight n W h hMono p
  unfold thresholdEdges
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrank p]

set_option linter.unusedVariables false in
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
public theorem costIntegrated_reweight_invariant (n : ℕ) (hn : 2 ≤ n)
    (W : Fin n → Fin n → ℝ) (hSymm : ∀ i j, W i j = W j i)
    (hDiag : ∀ i, W i i = 0) (h : ℝ → ℝ) (hMono : StrictMono h)
    (T : Finset (NodePair n) → ℝ) (p : PMF (Fin (numPairs n))) :
    costIntegrated n T (reweight n h W) p = costIntegrated n T W p := by
  have hth : ∀ t : ℕ,
      thresholdEdges n (reweight n h W) t = thresholdEdges n W t :=
    fun t => thresholdEdges_reweight n W h hMono t
  unfold costIntegrated
  apply Finset.sum_congr rfl
  intro t _
  rw [hth]

end WantedExt.Biology.CostIntegrationInvarianceWanted
