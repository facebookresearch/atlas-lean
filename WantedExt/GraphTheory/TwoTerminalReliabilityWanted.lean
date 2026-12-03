/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Greedy.GraphicMatroid
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.MeasureTheory.Measure.Prod
public import Batteries.Util.ProofWanted

/-!
# Two-terminal reliability under independent edge retention

Source: E. D. Kim, A. Sabharwal, A. R. Vetta and M. Blanchette (2010),
[Theorems 1–2 and Appendix, Facts 1–2](https://doi.org/10.1186/1748-7188-5-34).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TwoTerminalReliability

open SimpleGraph ProbabilityTheory

/-- The probability that `s` and `t` are connected after retaining each edge of `G`
independently with probability `p`. Reachability includes the length-zero path. -/
noncomputable def reliability {V : Type*} (G : SimpleGraph V) (p : unitInterval) (s t : V) : ℝ :=
  (setBernoulli G.edgeSet p).real {S | (fromEdgeSet S).Reachable s t}

/-- Two graphs on a common vertex set are sampled independently and their surviving edges
are then joined. In particular, an edge present in both graphs gets two independent trials;
the union is taken only after sampling, when only reachability matters. -/
noncomputable def joinedReliability {V : Type*} (G₁ G₂ : SimpleGraph V) (p : unitInterval)
    (s t : V) : ℝ :=
  ((setBernoulli G₁.edgeSet p).prod (setBernoulli G₂.edgeSet p)).real
    {S | (fromEdgeSet (S.1 ∪ S.2)).Reachable s t}

/-- Series composition (Fact 1). The pieces live on vertex sets meeting only at `c`;
vertices added to either piece to put both on a common type are isolated in that piece. -/
theorem_wanted reliability_series {V : Type*} [Finite V] (G₁ G₂ : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (V₁ V₂ : Set V) (s c t : V)
    (h₁ : G₁.support ⊆ V₁)
    (h₂ : G₂.support ⊆ V₂) (hcut : V₁ ∩ V₂ = {c})
    (hs : s ∈ V₁) (hsc : s ≠ c) (ht : t ∈ V₂) (htc : t ≠ c) :
    reliability (G₁ ⊔ G₂) p s t = reliability G₁ p s c * reliability G₂ p c t

/-- Parallel composition (Fact 2). Outside the two identified terminals no vertex is
incident to edges in both pieces. The two copies of a possible common terminal edge survive
independently. -/
theorem_wanted reliability_parallel {V : Type*} [Finite V] (G₁ G₂ : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s t : V) (hst : s ≠ t)
    (hcut : G₁.support ∩ G₂.support ⊆ {s, t}) :
    joinedReliability G₁ G₂ p s t =
      reliability G₁ p s t + reliability G₂ p s t - reliability G₁ p s t * reliability G₂ p s t

/-- Theorem 1. A pair in a connected graph forms a cut edge exactly when its reliability is
`p` and all cross-part reliabilities factor through the pair. Equalities in the comparison
put a vertex on the `u` side. Adjacency is recognized, not assumed. -/
theorem_wanted cutEdge_iff_reliability {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hG : G.Connected) (u v : V) :
    (G.Adj u v ∧ Cslib.Algorithms.Lean.GraphicMatroid.bridgeIn G.edgeFinset s(u, v) = true) ↔
      reliability G p u v = (p : ℝ) ∧
      ∀ s t : V, reliability G p s v ≤ reliability G p s u →
        reliability G p t u < reliability G p t v →
        reliability G p s t = reliability G p s u * (p : ℝ) * reliability G p v t

/-- Theorem 2(i). From a degree-two vertex the reliability to any *other* vertex is
strictly smaller than the probability that at least one incident edge survives. -/
theorem_wanted reliability_lt_two_mul_sub_sq {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (ht : t ≠ s) :
    reliability G p s t < 2 * (p : ℝ) - (p : ℝ) ^ 2

/-- Theorem 2(ii), equality: the two neighbors have equal reliability from `s`, even if
there is no fourth vertex. -/
theorem_wanted reliability_neighbors_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) :
    reliability G p s u = reliability G p s v

/-- Theorem 2(ii), strict comparison: any vertex other than `s` and its two neighbors
has strictly smaller reliability from `s` than either neighbor. -/
theorem_wanted reliability_lt_neighbor {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (hts : t ≠ s)
    (htu : t ≠ u) (htv : t ≠ v) :
    reliability G p s t < reliability G p s u

/-- Theorem 2(iii). For a non-neighbor in the same component as `s`, at least one neighbor
has strictly greater reliability to that target than `s` does. -/
theorem_wanted reliability_lt_max_neighbors {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (hp₀ : 0 < p) (hp₁ : p < 1) (s u v : V)
    (huv : u ≠ v) (hN : G.neighborSet s = {u, v}) (t : V) (hts : t ≠ s)
    (htu : t ≠ u) (htv : t ≠ v) (hreach : G.Reachable s t) :
    reliability G p s t < max (reliability G p u t) (reliability G p v t)

end MathlibExt.GraphTheory.TwoTerminalReliability
