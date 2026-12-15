/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A transient hyperbolic graph without transient subtrees (Benjamini, Open problem 1.62)

I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture notes), Open problem 1.62: show
that a bounded degree transient hyperbolic graph contains a transient subtree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real

@[expose] public section

namespace MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008Wanted

/-!
Source: I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture notes), Open problem 1.62.
UnsolvedMath record UM-10000008 (`AMR-099-0008`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Graphs are connected simple graphs with bounded degree; hyperbolicity is Gromov's four-point
condition `(x | z)_w ≥ min((x | y)_w, (y | z)_w) - δ` for the graph metric (equivalent to thin
triangles for graphs); it is the inequality of MathlibExt's `Metric.IsGromovHyperbolic`, written for
`SimpleGraph.dist` because that predicate needs a `PseudoMetricSpace` instance, which a graph does
not carry. Transience of simple random walk on an infinite graph is the finiteness of the expected
number of returns `∑ₙ pₙ(o, o)`, with `pₙ(o, o)` the sum over closed walks of length `n` at `o` of
`∏ 1/deg`; finite graphs are not transient (on a one-vertex graph the walk sum would see no
returns). A subtree is a subgraph that is a tree, with its own random walk.
-/

/-- The degree of `v`: the cardinality of its neighbour set (finite for bounded-degree graphs). -/
noncomputable def vertexDegree {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- The weighted return sum of `G` at `o` after `n` steps: the sum over closed walks of length `n`
at `o` of `∏ 1 / deg` over the vertices the walk leaves, where `deg` is the `ncard` of the
neighbour set (`0` for an infinite one) and `0⁻¹ = ∞` in `ENNReal`. It is the `n`-step return
probability of simple random walk when every vertex has finitely many neighbours and at least one;
otherwise it need not be: at the centre of an infinite star the two-step value is `∞`, and at an
isolated vertex the value is `1` at `n = 0` and `0` afterwards. -/
noncomputable def returnProb {V : Type*} (G : SimpleGraph V) (o : V) (n : ℕ) : ENNReal :=
  ∑' w : {w : G.Walk o o // w.length = n},
    (w.1.support.dropLast.map fun v => ((vertexDegree G v : ENNReal))⁻¹).prod

/-- `G` is infinite and, at some vertex `o`, the weighted return sums have a finite total,
`∑ₙ returnProb G o n ≠ ⊤`. When every vertex has finitely many neighbours and at least one, this
total is the expected number of visits of simple random walk from `o` to `o`, time `0` included, so
the predicate says that the walk started at `o` is transient. Without that condition the reading
fails: the infinite graph with no edges satisfies the definition (its total is `1`). Finite graphs
are excluded: on a one-vertex graph the walk sum would count no returns after time `0`, although
the walk never leaves its vertex. -/
def IsTransient {V : Type*} (G : SimpleGraph V) : Prop :=
  Infinite V ∧ ∃ o : V, ∑' n, returnProb G o n ≠ ⊤

/-- `G` has bounded degree. -/
def HasBoundedDegree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : ℕ, ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ D

/-- The Gromov product `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2` for the graph metric. -/
noncomputable def gromovProduct {V : Type*} (G : SimpleGraph V) (x y w : V) : ℝ :=
  ((G.dist x w : ℝ) + G.dist y w - G.dist x y) / 2

/-- `G` is Gromov hyperbolic (four-point condition for the graph metric). -/
def IsGromovHyperbolic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℝ, ∀ x y z w : V,
    min (gromovProduct G x y w) (gromovProduct G y z w) - δ ≤ gromovProduct G x z w

/-- **Benjamini's question on transient subtrees, bounded-degree version.**

The statement that every connected simple graph $G$ (on a vertex set of any cardinality) of bounded
degree that is Gromov hyperbolic for its graph distance (some $\delta$ with $(x \mid z)_w \ge
\min\{(x \mid y)_w, (y \mid z)_w\} - \delta$ for all vertices, where $(x \mid y)_w = \tfrac12(d(x,
w) + d(y, w) - d(x, y))$) and transient (infinite, with $\sum_n p_n(o, o) < \infty$ for some vertex
$o$, $p_n(o, o)$ the sum over closed walks of length $n$ at $o$ of the products of $1/\deg$ over the
vertices left) has a subgraph that is a tree and is itself transient for its own degrees. Stated
here as a proposition; its resolution: [A transient hyperbolic graph without transient
subtrees](transient-hyperbolic-has-transient-subtr-2.md).

Benjamini asks the question without the degree bound, as stated by Carmesin, Federici and
Georgakopoulos: “it is natural to ask for conditions on a transient graph that would imply a
transient subtree. In this spirit, Benjamini [4, Open Problem 1.62] asks whether hyperbolicity is
such a condition.” (2017, §1, p. 1). Their counterexample (Theorem 6.1) has bounded degree, so it
answers both versions negatively.

Source: I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture notes), Open problem 1.62,
as stated in J. Carmesin, B. Federici and A. Georgakopoulos (2017), §1, p. 1.

Source: J. Carmesin, B. Federici and A. Georgakopoulos, “A Liouville hyperbolic souvlaki”,
Electron. J. Probab. 22 (2017), no. 36, doi:10.1214/17-EJP44: §1, p. 1 (Benjamini's question) and
Theorem 6.1 (the negative answer). -/
def transientHyperbolicHasTransientSubtree : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → HasBoundedDegree G → IsGromovHyperbolic G →
    IsTransient G → ∃ H : G.Subgraph, H.coe.IsTree ∧ IsTransient H.coe

/--
Resolved false: Carmesin, Federici and Georgakopoulos constructed a bounded-degree, transient,
Gromov-hyperbolic (even Liouville) graph every subtree of which is recurrent, answering Benjamini's
question in the negative. Source: I. Benjamini, Coarse Geometry and Randomness (Saint-Flour lecture
notes), Open problem 1.62; resolution: J. Carmesin, B. Federici and A. Georgakopoulos, A Liouville
hyperbolic souvlaki, Electron. J. Probab. 22 (2017), no. 36, 1-19, doi:10.1214/17-EJP44,
arXiv:1603.06712, Theorem 6.1 (arXiv numbering): the graph Ψ̄ is a bounded degree transient
Gromov-hyperbolic graph that does not contain a transient subtree; Introduction: "Benjamini [Open
Problem 1.62] asks whether hyperbolicity is such a condition. We answer this in the negative",
https://arxiv.org/abs/1603.06712.
-/
public theorem_wanted transientHyperbolicHasTransientSubtree_refuted :
    ¬ transientHyperbolicHasTransientSubtree

end MathlibExt.GraphTheory.TransientHyperbolicGraphTransientSubtreeAMR99Problem0008Wanted
