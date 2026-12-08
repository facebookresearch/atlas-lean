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

/-- The aggregate load counts an undirected edge in either traversal direction. -/
noncomputable def edgeLoad {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (s t : Fin k → V) (f : PathFlow G k s t) (u v : V) : ℝ := by
  classical
  exact ∑ i, ∑' p : G.Path (s i) (t i),
    if s(u, v) ∈ p.val.edges then (f i p : ℝ) else 0

/-- The directed arc flow induced by the path weights of one commodity. -/
noncomputable def arcFlow {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (s t : Fin k → V) (f : PathFlow G k s t) (i : Fin k) (u v : V) : ℝ := by
  classical
  exact ∑' p : G.Path (s i) (t i),
    if (u, v) ∈ p.val.darts.map (fun a => a.toProd) then (f i p : ℝ) else 0

/-- Throughput `λ` routes exactly `λ * d i` for each commodity within shared capacities. -/
def IsConcurrentFlow {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0)
    (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) (lambda : ℝ)
    (f : PathFlow G k s t) : Prop :=
  0 ≤ lambda ∧
    (∀ i, (∑' p : G.Path (s i) (t i), (f i p : ℝ)) = lambda * (d i : ℝ)) ∧
    ∀ u v, edgeLoad G k s t f u v ≤ edgeCapacity G c u v

/-- The set of achievable concurrent throughputs. -/
def achievableThroughputs {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0)
    (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : Set ℝ :=
  {lambda | ∃ f : PathFlow G k s t, IsConcurrentFlow G c k s t d lambda f}

/-- The maximum concurrent flow value is the supremum of achievable throughputs. -/
noncomputable def maximumConcurrentFlow {V : Type*} (G : SimpleGraph V)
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

/-- The sparsest cut value; under the theorem's hypotheses this infimum is a minimum. -/
noncomputable def sparsestCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : G.edgeSet → ℝ≥0) (k : ℕ)
    (s t : Fin k → V) (d : Fin k → ℝ≥0) : ℝ :=
  sInf (cutRatios G c k s t d)

/-- The semimetric objective, with each undirected edge counted once. -/
noncomputable def semimetricCost {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (m : PseudoMetricSpace V) : ℝ :=
  (∑ u, ∑ v, edgeCapacity G c u v * m.dist u v) / 2

/-- Semimetrics normalized to have demand-weighted terminal distance one. -/
def normalizedSemimetrics {V : Type*} (k : ℕ) (s t : Fin k → V)
    (d : Fin k → ℝ≥0) : Set (PseudoMetricSpace V) :=
  {m | (∑ i, (d i : ℝ) * m.dist (s i) (t i)) = 1}

/-- The normalized semimetric LP relaxation value. -/
noncomputable def semimetricRelaxation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.edgeSet → ℝ≥0) (k : ℕ) (s t : Fin k → V) (d : Fin k → ℝ≥0) : ℝ :=
  sInf (semimetricCost G c '' normalizedSemimetrics k s t d)

/-- The flow–cut gap is defined for positive maximum concurrent throughput. -/
noncomputable def flowCutGap (lambda : {x : ℝ // 0 < x}) (φ : ℝ) : ℝ := φ / lambda.val

/-- **Weak duality of multicommodity flow and sparsest cut.** Multicommodity flow and sparsest-cut
weak duality for a finite undirected graph with nonnegative capacities, at least one commodity,
distinct terminals, nonnegative demands, and positive total demand. Path weights route exactly the
prescribed concurrent demand and share each undirected capacity across all commodities and both
directions.

The achievable set is nonempty and bounded above, its supremum bounds every positive-demand cut, and
the sparsest-cut infimum is attained. The maximum concurrent throughput is at most both the sparsest
cut and the semimetric LP relaxation (normalized by total demand-weighted terminal distance one).
Pseudometrics permit distinct vertices at distance zero. Unit demand on each unordered pair gives
separated demand `|S| * |V \ S|`. The flow–cut gap is the ratio of sparsest cut to positive maximum
throughput. No connectivity or positive-capacity assumption is imposed. The well-definedness
conclusions justify using real suprema and infima.

Sources: T. Leighton and S. Rao, "Multicommodity max-flow min-cut theorems and their use in
designing approximation algorithms", Journal of the ACM 46(6) (1999), 787–832, §1.2,
https://doi.org/10.1145/331524.331526; D. P. Williamson and D. B. Shmoys, The Design of
Approximation Algorithms, Cambridge University Press (2011), Exercise 8.6, §§15.1, 15.4,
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
