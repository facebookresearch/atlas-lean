/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace WantedExt.Biology.TreeChildNetworkGrowthWanted

open Filter Topology Asymptotics

open Classical in
/-- The number of parents of a vertex. -/
noncomputable def inDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  (G.parentsOf v).card

/-- The number of children of a vertex. -/
noncomputable def outDegree {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ :=
  Nat.card {w : V // G.Adj v w}

/-- A tree-child network on the root `none` and the non-root vertices `Fin N`: an acyclic
directed graph in which every vertex is reachable from the root, the root has in-degree 0 and
out-degree 1, every other vertex is a leaf (in-degree 1, out-degree 0), a tree vertex (in-degree
1, out-degree 2) or a reticulation (in-degree 2, out-degree 1), and every vertex with a child has
a child of in-degree 1. Adjacency is a relation, so parallel edges are excluded. -/
def IsTreeChild (N : ℕ) (G : Digraph (Option (Fin N))) : Prop :=
  G.IsAcyclic ∧
    inDegree G none = 0 ∧ outDegree G none = 1 ∧
    (∀ v, Relation.ReflTransGen G.Adj none v) ∧
    (∀ v, v ≠ none →
      (inDegree G v = 1 ∧ (outDegree G v = 0 ∨ outDegree G v = 2)) ∨
        (inDegree G v = 2 ∧ outDegree G v = 1)) ∧
    ∀ v, outDegree G v ≠ 0 → ∃ w, G.Adj v w ∧ inDegree G w = 1

open Classical in
/-- The number of leaves of a finite directed graph, its vertices with no outgoing edge. -/
noncomputable def leafCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  G.leaves.card

/-- The number of reticulation vertices of a binary phylogenetic network, its vertices of
in-degree 2. -/
noncomputable def reticulationCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  Nat.card {v : V // inDegree G v = 2}

/-- The number of tree-child networks (in the sense of `IsTreeChild`) whose `N` non-root
vertices are bijectively labelled, counted once per adjacency relation on the root and the `N`
labelled vertices. -/
noncomputable def nodeLabelledCount (N : ℕ) : ℕ :=
  Nat.card {G : Digraph (Option (Fin N)) // IsTreeChild N G}

/-- Presentations of tree-child networks (in the sense of `IsTreeChild`) with `n` labelled
leaves and `k` reticulations: a tree-child network on `2(n + k) - 1` named non-root vertices
together with an injective labelling of its leaves by `1, …, n` that labels exactly the leaves.
Presentations that differ only in the names of the unlabelled vertices are identified by
`LeafLabelledIso`. -/
def LeafLabelledPresentation (n k : ℕ) :=
  {p : Digraph (Option (Fin (2 * (n + k) - 1))) ×
      (Fin n ↪ Option (Fin (2 * (n + k) - 1))) //
    IsTreeChild (2 * (n + k) - 1) p.1 ∧ reticulationCount p.1 = k ∧
      ∀ v, outDegree p.1 v = 0 ↔ ∃ i, p.2 i = v}

/-- Isomorphism of presentations, fixing the root and every leaf label. -/
def LeafLabelledIso (n k : ℕ) (p q : LeafLabelledPresentation n k) : Prop :=
  ∃ e : Option (Fin (2 * (n + k) - 1)) ≃ Option (Fin (2 * (n + k) - 1)),
    e none = none ∧ (∀ i, e (p.val.2 i) = q.val.2 i) ∧
      ∀ u v, p.val.1.Adj u v ↔ q.val.1.Adj (e u) (e v)

/-- `TC(n,k)`: the number of tree-child networks with `n` labelled leaves and `k` reticulations,
up to root- and label-preserving isomorphism, that is, the number of isomorphism classes of their
presentations. The notation `TC(n,k)` is that of Fuchs, Yu and Zhang. -/
noncomputable def leafLabelledCount (n k : ℕ) : ℕ :=
  Nat.card (Quot (LeafLabelledIso n k))

/-- The dominant factor `(3/e^5)^(N/4) N^(5N/4)`, with real exponents. -/
noncomputable def growthScale (N : ℕ) : ℝ :=
  (3 / Real.exp 5) ^ ((N : ℝ) / 4) * (N : ℝ) ^ (5 * (N : ℝ) / 4)

/-- Exponential growth of node-labelled tree-child networks, including the reduction to
leaf-labelled counts and the lower and upper refinements. Every tree-child network with `N`
non-root vertices, `n` leaves and `k` reticulations has `2(n + k) = N + 1`, so there is none for
even `N`. Every asymptotic runs through
`N = 2m + 1`. The root has out-degree one, and the networks are finite connected DAGs without
parallel edges. The normalized fourth-root limit is the formulation of
`(3/e^5 + o(1))^(N/4) N^(5N/4)`; it does not assert asymptotic equivalence to `growthScale`.
The natural-number quotient `(N + 6) / 4` is `ceil((N + 3) / 4)` in the reduction formula.

The Airy function `Ai` is specified by `Ai''(x) = x Ai(x)` and its standard initial values
`Ai(0) = 1/(3^(2/3) Γ(2/3))`, `Ai'(0) = -1/(3^(1/3) Γ(1/3))`; these characterize the unique
real Airy solution. `ha₁` says that `a₁` is its largest real zero (approximately `-2.3381`).
The lower bound is expressed as the lower comparison function being big-O of the count.

Sources: Michael Fuchs, Guan-Ru Yu and Louxin Zhang, "On the asymptotic growth of the number
of tree-child networks", European Journal of Combinatorics 93 (2021), 103278,
https://doi.org/10.1016/j.ejc.2020.103278; arXiv:2003.08049,
https://doi.org/10.48550/arXiv.2003.08049, Corollary 1, Lemma 6 and Propositions 6–7.
Airy initial values: NIST Digital Library of Mathematical Functions, §9.2,
https://dlmf.nist.gov/9.2. -/
public theorem_wanted nodeLabelledCount_growth
    (Ai : ℝ → ℝ)
    (hAi : ∀ x, HasDerivAt Ai (deriv Ai x) x)
    (hAiODE : ∀ x, HasDerivAt (deriv Ai) (x * Ai x) x)
    (hAiZero : Ai 0 = 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)))
    (hAiDerivZero : deriv Ai 0 = -1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)))
    (a₁ : ℝ) (ha₁ : IsGreatest {x : ℝ | Ai x = 0} a₁) :
    (∀ (N : ℕ) (G : Digraph (Option (Fin N))), IsTreeChild N G →
      2 * (leafCount G + reticulationCount G) = N + 1) ∧
    (∀ N : ℕ, Even N → nodeLabelledCount N = 0) ∧
    (∀ N : ℕ, Odd N →
      (nodeLabelledCount N : ℝ) =
        ∑ n ∈ Finset.Icc ((N + 6) / 4) ((N + 1) / 2),
          (N.factorial : ℝ) / (n.factorial : ℝ) *
            (leafLabelledCount n ((N + 1) / 2 - n) : ℝ)) ∧
    Tendsto (fun m : ℕ =>
      ((nodeLabelledCount (2 * m + 1) : ℝ) /
        ((2 * m + 1 : ℕ) : ℝ) ^ (5 * ((2 * m + 1 : ℕ) : ℝ) / 4)) ^
          (4 / ((2 * m + 1 : ℕ) : ℝ))) atTop (𝓝 (3 / Real.exp 5)) ∧
    ((fun m : ℕ =>
      ((2 * m + 1 : ℕ) : ℝ) ^ (1 / 12 : ℝ) *
        Real.exp (a₁ * (3 * ((2 * m + 1 : ℕ) : ℝ) / 4) ^ (1 / 3 : ℝ)) *
          growthScale (2 * m + 1)) =O[atTop]
      (fun m : ℕ => (nodeLabelledCount (2 * m + 1) : ℝ))) ∧
    ((fun m : ℕ => (nodeLabelledCount (2 * m + 1) : ℝ)) =O[atTop]
      (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (Real.sqrt (3 * ((2 * m + 1 : ℕ) : ℝ)) / 2) *
          growthScale (2 * m + 1)))

end WantedExt.Biology.TreeChildNetworkGrowthWanted
