/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.MatchingPolytope

/-!
# b-matchings and capacitated b-matchings

**A b-matching respects vertex degree bounds; capacities also bound edge multiplicities.**
Definitions for a finite undirected multigraph with vertex type `V`, edge type `E` and an
endpoint map `ends` giving each edge its unordered endpoints. Parallel edges remain distinct;
loops contribute twice their multiplicity to the degree.

Source: J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear
programs", in *Combinatorial Structures and Their Applications* (1970), pp. 89–92.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A (2003),
§§31.1 and 32.1.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BMatching

variable {V E : Type*}

/-- **Weighted degree of a vertex.**
For an endpoint map `ends` and edge multiplicities $x$, the weighted degree $x(\delta(v))$ of a
vertex $v$: the sum over the edges $e$ of the number of times $v$ is an endpoint of $e$, times
$x(e)$. Parallel edges remain distinct; loops contribute twice their multiplicity. -/
def weightedDegree [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (x : E → ℕ) (v : V) : ℕ :=
  ∑ e, (ends e).toMultiset.count v * x e

/-- **b-matching.**
For an endpoint map `ends` and vertex bounds $b$, edge multiplicities $x$ form a b-matching if
$x(\delta(v)) \le b(v)$ at every vertex $v$ (`weightedDegree`). A b-matching has nonnegative
integral edge multiplicities and satisfies every natural-number vertex bound. -/
def IsBMatching [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (b : V → ℕ) (x : E → ℕ) : Prop :=
  ∀ v, weightedDegree ends x v ≤ b v

/-- **Capacitated b-matching.**
For an endpoint map `ends`, vertex bounds $b$ and edge capacities $u$, edge multiplicities $x$ form
a $u$-capacitated b-matching if they form a b-matching and $x(e) \le u(e)$ for every edge $e$. A
capacitated b-matching also satisfies every edge capacity in $\mathbb{N} \cup \{\top\}$, where
$\top$ means no upper bound. -/
def IsCapacitatedBMatching [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (b : V → ℕ)
    (u : E → ℕ∞) (x : E → ℕ) : Prop :=
  IsBMatching ends b x ∧ ∀ e, (x e : ℕ∞) ≤ u e

/-- **Perfect b-matching.**
For an endpoint map `ends` and vertex bounds $b$, edge multiplicities $x$ form a perfect b-matching
if they form a b-matching and $x(\delta(v)) = b(v)$ at every vertex $v$. A perfect b-matching
attains every vertex bound. -/
def IsPerfectBMatching [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (b : V → ℕ)
    (x : E → ℕ) : Prop :=
  IsBMatching ends b x ∧ ∀ v, weightedDegree ends x v = b v

open Classical in
/-- **Simple b-matching.**
On a simple graph $G$ with vertex bounds $b$, multiplicities $x$ on the edges of $G$ form a simple
b-matching if $x(\delta(v)) \le b(v)$ at every vertex $v$ and $x(e) \le 1$ on every edge $e$. Unit
capacities on a simple graph define simple b-matchings. -/
def IsSimpleBMatching [Fintype V] [DecidableEq V] (G : SimpleGraph V) (b : V → ℕ)
    (x : G.edgeSet → ℕ) : Prop :=
  (∀ v, weightedDegree (fun e : G.edgeSet => e.val) x v ≤ b v) ∧ ∀ e, (x e : ℕ∞) ≤ 1

/-- **Capacitated b-matching polytope.**
For an endpoint map `ends` on an edge type $E$, vertex bounds $b$ and edge capacities $u$, the
convex hull in $\mathbb{R}^E$ of the $u$-capacitated b-matchings. The capacitated b-matching
polytope is the convex hull of the feasible integral vectors embedded coordinatewise in real edge
space. -/
def bMatchingPolytope [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (b : V → ℕ)
    (u : E → ℕ∞) : Set (E → ℝ) :=
  convexHull ℝ {y | ∃ x : E → ℕ, IsCapacitatedBMatching ends b u x ∧ y = fun e => (x e : ℝ)}

end MathlibExt.Combinatorics.BMatching
