/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Ramanujan graphs and bipartite Ramanujan graphs

A connected `d`-regular graph is *Ramanujan* when every eigenvalue of its adjacency matrix other
than `d` and `-d` has absolute value at most `2 √(d - 1)` (A. Lubotzky, R. Phillips and
P. Sarnak, *Ramanujan graphs*, Combinatorica 8 (1988); A. W. Marcus, D. A. Spielman and
N. Srivastava, *Interlacing families I: bipartite Ramanujan graphs of all degrees*, Ann. of Math.
182 (2015), arXiv:1304.4132, Section 2.1, where `d`, and `-d` when the graph is bipartite, are
the trivial eigenvalues). A `d`-regular bipartite graph is *bipartite Ramanujan* when all its
eigenvalues but the largest and the smallest lie in `[-2 √(d - 1), 2 √(d - 1)]`, the convention
of Marcus, Spielman and Srivastava's Theorem 5.5.

* `IsRamanujan G d`: `G` is connected and `d`-regular, and every adjacency eigenvalue
  `λ ≠ ± d` has `|λ| ≤ 2 √(d - 1)`;
* `IsBipartiteRamanujan G d`: `G` is `d`-regular and bipartite, and every adjacency eigenvalue
  but the largest and the smallest, in decreasing order with multiplicity, has
  `|λ| ≤ 2 √(d - 1)`.

Eigenvalues are those of the real adjacency matrix, as Mathlib's
`Matrix.IsHermitian.eigenvalues` and `Matrix.IsHermitian.eigenvalues₀` give them. Lean's
`Real.sqrt` is `0` on negative numbers, so `2 √(d - 1)` reads as `0` when `d = 0`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RamanujanGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ramanujan graph.** Let $G$ be a finite simple graph, let $d$ be a natural number, and let
$\lambda_v$ ($v \in V$) be the eigenvalues of the real adjacency matrix of $G$, counted with
multiplicity. $G$ is a *Ramanujan graph of degree $d$* when it is connected and $d$-regular and
every eigenvalue $\lambda_v$ with $\lambda_v \ne d$ and $\lambda_v \ne -d$ satisfies
$|\lambda_v| \le 2\sqrt{d - 1}$ (read as $|\lambda_v| \le 0$ when $d = 0$). Source:
A. Lubotzky, R. Phillips and P. Sarnak, *Ramanujan graphs*, Combinatorica 8 (1988); A. W. Marcus,
D. A. Spielman and N. Srivastava, *Interlacing families I: bipartite Ramanujan graphs of all
degrees*, Ann. of Math. 182 (2015), arXiv:1304.4132, Section 2.1, which calls $d$, and $-d$ for a
bipartite graph, the trivial eigenvalues. -/
def IsRamanujan (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.Connected ∧ G.IsRegularOfDegree d ∧
    ∀ v : V, (G.isHermitian_adjMatrix ℝ).eigenvalues v ≠ d →
      (G.isHermitian_adjMatrix ℝ).eigenvalues v ≠ -(d : ℝ) →
        |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- **Bipartite Ramanujan graph.** Let $G$ be a finite simple graph on $N$ vertices, let $d$ be a
natural number, and let $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_N$ be the eigenvalues of
the real adjacency matrix of $G$ in decreasing order, counted with multiplicity. $G$ is a
*bipartite Ramanujan graph of degree $d$* when it is $d$-regular and bipartite (it has a proper
colouring with two colours) and $|\lambda_i| \le 2\sqrt{d - 1}$ for every $i$ with
$2 \le i \le N - 1$ (read as $|\lambda_i| \le 0$ when $d = 0$): only the largest and the smallest
eigenvalue are exempt. Source: A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing
families I: bipartite Ramanujan graphs of all degrees*, Ann. of Math. 182 (2015),
arXiv:1304.4132, Section 2.1 and Theorem 5.5. -/
def IsBipartiteRamanujan (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧ G.Colorable 2 ∧
    ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → (i : ℕ) + 1 ≠ Fintype.card V →
      |(G.isHermitian_adjMatrix ℝ).eigenvalues₀ i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

end MathlibExt.Combinatorics.RamanujanGraph
