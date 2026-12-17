/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace MathlibExt.GraphTheory.MulticommodityFlowSparsestCutWanted

open scoped BigOperators NNReal
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-- Nonnegative undirected edge capacities, extended by zero to nonedges. -/
noncomputable def edgeCapacity {V : Type*} (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (u v : V) : ℝ := by
  classical
  exact if h : s(u, v) ∈ G.edgeSet then (c ⟨s(u, v), h⟩ : ℝ) else 0

/-- Nonnegative weights on the simple paths of each commodity. -/
abbrev PathFlow {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (s t : Fin k → V) := ∀ i : Fin k, G.Path (s i) (t i) → ℝ≥0

/-- For a finite vertex type: the load on `{u, v}` is the sum, over all commodities, of the weights
of their paths that use this edge in either direction. -/
noncomputable def edgeLoad {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (s t : Fin k → V) (f : PathFlow G k s t) (u v : V) : ℝ := by
  classical
  exact ∑ i, ∑' p : G.Path (s i) (t i),
    if s(u, v) ∈ p.val.edges then (f i p : ℝ) else 0

/-- For a finite vertex type: the flow of commodity `i` on the arc `(u, v)` is the sum of its
weights on paths traversing `u` immediately followed by `v`. -/
noncomputable def arcFlow {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (s t : Fin k → V) (f : PathFlow G k s t) (i : Fin k) (u v : V) : ℝ := by
  classical
  exact ∑' p : G.Path (s i) (t i),
    if (u, v) ∈ p.val.darts.map (fun a => a.toProd) then (f i p : ℝ) else 0

/-- For a finite vertex type: throughput `λ ≥ 0` routes exactly `λ * d i` for each commodity within
shared capacities, that is, each commodity's path weights sum to `λ * d i` and the load on every
edge is at most its capacity. -/
def IsConcurrentFlow {V : Type*} [Fintype V] (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0)
    (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) (lambda : ℝ)
    (f : PathFlow G k s t) : Prop :=
  0 ≤ lambda ∧
    (∀ i, (∑' p : G.Path (s i) (t i), (f i p : ℝ)) = lambda * (d i : ℝ)) ∧
    ∀ u v, edgeLoad G k s t f u v ≤ edgeCapacity G c u v

/-- For a finite vertex type: a real number `λ` belongs to this set exactly when some assignment of
path weights is a concurrent flow of throughput `λ`. -/
def achievableThroughputs {V : Type*} [Fintype V] (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0)
    (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : Set ℝ :=
  {lambda | ∃ f : PathFlow G k s t, IsConcurrentFlow G c k s t d lambda f}

/-- For a finite vertex type: the real supremum of the achievable throughputs when they are bounded
above; the value is zero when they are unbounded. -/
noncomputable def maximumConcurrentFlow {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : ℝ :=
  sSup (achievableThroughputs G c k s t d)

/-- Demand separated by a cut, counting each commodity once. -/
noncomputable def cutDemand {V : Type*} [DecidableEq V] (k : ℕ)
    (s t : Fin k → V) (d : Fin k → ℝ≥0) (S : Finset V) : ℝ :=
  ∑ i, if (s i ∈ S ∧ t i ∉ S) ∨ (t i ∈ S ∧ s i ∉ S) then (d i : ℝ) else 0

/-- Ratios of cut capacity to strictly positive separated demand. -/
def cutRatios {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : Set ℝ :=
  {r | ∃ S : Finset V, 0 < cutDemand k s t d S ∧
    r = cutCapacity (edgeCapacity G c) S / cutDemand k s t d S}

/-- The infimum of cut capacity divided by separated demand over cuts with positive separated
demand; the value is zero if there are no such cuts. -/
noncomputable def sparsestCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0) (k : ℕ)
    (s t : Fin k → V) (d : Fin k → ℝ≥0) : ℝ :=
  sInf (cutRatios G c k s t d)

/-- Sum `c({u, v}) · dist(u, v)` over undirected edges `{u, v}`, counting each edge once. -/
noncomputable def semimetricCost {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (m : PseudoMetricSpace V) : ℝ :=
  (∑ u, ∑ v, edgeCapacity G c u v * m.dist u v) / 2

/-- Semimetrics normalized to have demand-weighted terminal distance one. -/
def normalizedSemimetrics {V : Type*} (k : ℕ) (s t : Fin k → V)
    (d : Fin k → ℝ≥0) : Set (PseudoMetricSpace V) :=
  {m | (∑ i, (d i : ℝ) * m.dist (s i) (t i)) = 1}

/-- The infimum of the semimetric cost over pseudometrics satisfying `∑ᵢ dᵢ dist(sᵢ, tᵢ) = 1`; the
value is zero if this set is empty. -/
noncomputable def semimetricRelaxation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : ℝ :=
  sInf (semimetricCost G c '' normalizedSemimetrics k s t d)

/-- For positive throughput `λ` and cut value `φ`, the gap is `φ / λ`. -/
noncomputable def flowCutGap (lambda : {x : ℝ // 0 < x}) (φ : ℝ) : ℝ := φ / lambda.val

/-- **Weak duality of multicommodity flow and sparsest cut.** Multicommodity flow and sparsest-cut
weak duality for a finite undirected graph with nonnegative capacities, at least one commodity,
distinct terminals, nonnegative demands, and positive total demand. Path weights route exactly the
prescribed concurrent demand and share each undirected capacity across all commodities and both
directions.

The achievable throughputs form a nonempty bounded-above set with least upper bound `λ*`. The
positive-demand cut ratios form a nonempty set with minimum `φ*`. For any concurrent path flow of
throughput `r`, commodity `i` induces a feasible directed flow with net outflow `r dᵢ` at its
source. For each cut `S` with positive separated demand, `λ* dem(S) ≤ cap(S)`, so `λ* ≤ φ*`.
Pseudometrics with `∑ᵢ dᵢ dist(sᵢ, tᵢ) = 1` exist, and `λ*` is at most the infimum of their costs.
With exactly one unit-demand commodity for each unordered pair of distinct vertices,
`dem(S) = |S| · |V ∖ S|`. If `λ* > 0`, the gap `φ*/λ*` is at least 1. Pseudometrics permit
distinct vertices at distance zero. No connectivity or positive-capacity assumption is imposed.

Sources: T. Leighton and S. Rao, "Multicommodity max-flow min-cut theorems and their use in
designing approximation algorithms", Journal of the ACM 46(6) (1999), 787–832, §1.2,
https://doi.org/10.1145/331524.331526; D. P. Williamson and D. B. Shmoys, The Design of
Approximation Algorithms, Cambridge University Press (2011), Exercise 8.6 and §15.1 for the
sparsest-cut path-length relaxation (Exercise 8.6 assumes positive integral demands); §15.4 for unit
demand on each unordered pair,
https://doi.org/10.1017/CBO9780511921735. -/
public theorem_wanted multicommodityFlow_sparsestCut_weakDuality
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (k : ℕ) (hk : 1 ≤ k)
    (s t : Fin k → V) (hterm : ∀ i, s i ≠ t i) (d : Fin k → ℝ≥0)
    (hd : 0 < ∑ i, (d i : ℝ)) :
    let A := achievableThroughputs G c k s t d
    let lambda := maximumConcurrentFlow G c k s t d
    let R := cutRatios G c k s t d
    let φ := sparsestCut G c k s t d
    A.Nonempty ∧ BddAbove A ∧ IsLUB A lambda ∧
    R.Nonempty ∧ φ ∈ R ∧ IsGLB R φ ∧
    (∀ (r : ℝ) (f : PathFlow G k s t), IsConcurrentFlow G c k s t d r f →
      ∀ i : Fin k,
        IsFeasibleFlow (edgeCapacity G c) (s i) (t i) (arcFlow G k s t f i) ∧
        flowValue (s i) (arcFlow G k s t f i) = r * (d i : ℝ)) ∧
    (∀ S : Finset V, 0 < cutDemand k s t d S →
      lambda * cutDemand k s t d S ≤ cutCapacity (edgeCapacity G c) S) ∧
    lambda ≤ φ ∧
    (normalizedSemimetrics k s t d).Nonempty ∧
    lambda ≤ semimetricRelaxation G c k s t d ∧
    (∀ S : Finset V, (∀ i, d i = 1) →
      (∀ u v : V, u ≠ v → ∃! i : Fin k, s(s i, t i) = s(u, v)) →
      cutDemand k s t d S = (S.card : ℝ) * ((Finset.univ \ S).card : ℝ)) ∧
    ∀ hpos : 0 < lambda, 1 ≤ flowCutGap ⟨lambda, hpos⟩ φ

end MathlibExt.GraphTheory.MulticommodityFlowSparsestCutWanted
