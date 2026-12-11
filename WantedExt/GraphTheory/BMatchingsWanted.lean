/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.BMatching
public import MathlibExt.Combinatorics.MatchingPolytope

/-!
# B-matchings and capacitated b-matchings
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BMatchingsWanted

open MathlibExt.Combinatorics.BMatching

/-- **Unit bounds give ordinary matchings.**
For an endpoint map `ends`, edge multiplicities $x$ form a capacitated b-matching with unit vertex
bounds and unit edge capacities if and only if every $x(e)$ is $0$ or $1$, no edge $e$ with
$x(e) = 1$ is a loop, and any two distinct edges $e \ne f$ with $x(e) = x(f) = 1$ have disjoint
endpoint sets. Unit vertex and edge bounds recover ordinary matchings.

Source: J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear
programs", in *Combinatorial Structures and Their Applications* (1970), pp. 89–92.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A (2003),
§§31.1 and 32.1. -/
public theorem_wanted ordinaryMatching_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (x : E → ℕ) :
    IsCapacitatedBMatching ends (fun _ => 1) (fun _ => 1) x ↔
      (∀ e, x e = 0 ∨ x e = 1) ∧
      (∀ e, x e = 1 → ¬ (ends e).IsDiag) ∧
      (∀ e f, x e = 1 → x f = 1 → e ≠ f →
        Disjoint (ends e).toFinset (ends f).toFinset)

open Classical in
/-- **Simple b-matchings with unit bounds are matchings.**
On a simple graph $G$, multiplicities $x$ on the edges of $G$ form a simple b-matching with unit
vertex bounds if and only if, as a real vector, $x$ is the incidence vector `edgeIncidence` of a
matching subgraph $M$ of $G$. Unit vertex and edge bounds recover ordinary matchings, represented on
simple graphs by the incidence vectors of matching subgraphs.

Source: J. Edmonds and E. L. Johnson, "Matching: a well-solved class of integer linear
programs", in *Combinatorial Structures and Their Applications* (1970), pp. 89–92.

Source: A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A (2003),
§§31.1 and 32.1. -/
public theorem_wanted ordinarySimpleMatching_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : G.edgeSet → ℕ) :
    IsSimpleBMatching G (fun _ => 1) x ↔
      ∃ M : G.Subgraph, M.IsMatching ∧
        (fun e => (x e : ℝ)) =
          MathlibExt.Combinatorics.MatchingPolytopeWanted.edgeIncidence G M

end MathlibExt.GraphTheory.BMatchingsWanted
