/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.MatchingPolytope

/-!
# The Cunningham–Marsh formula

For a finite simple graph and integral edge weights, the maximum weight of a matching equals the
minimum of `∑_v y_v + ∑_U ⌊|U|/2⌋ z_U` over nonnegative integers `y_v` on the vertices and `z_U`
on the odd vertex sets covering each edge's weight: the dual of Edmonds' matching polytope
system has an integral optimum. Matchings and their incidence vectors are those of
`MathlibExt.Combinatorics.MatchingPolytopeWanted`.

## References

* [A. Schrijver, *A Course in Combinatorial Optimization* (§5.4, Corollary 5.6c, and §5.5,
  Theorem 5.7, pp. 93–94)][schrijver2017course]
-/

@[expose] public section

namespace WantedExt.GraphTheory.CunninghamMarshWanted

open Finset MathlibExt.Combinatorics.MatchingPolytopeWanted

/-- **The Cunningham–Marsh formula.** Let `G = (V, E)` be a finite simple graph and let `𝒪(V)` be
the family of vertex sets `U ⊆ V` of odd size `|U| ≥ 3`. For every integral weight `w ∈ ℤ^E` there
are nonnegative integers `y_v` for `v ∈ V` and `z_U` for `U ∈ 𝒪(V)` such that

* `y_u + y_v + ∑_{U ∈ 𝒪(V), e ⊆ U} z_U ≥ w_e` for every edge `e = {u, v}`, and
* the maximum weight `w(M) = ∑_{e ∈ M} w_e` of a matching `M` of `G` is
  `∑_{v ∈ V} y_v + ∑_{U ∈ 𝒪(V)} ⌊|U|/2⌋ z_U`.

That is, the system `x_e ≥ 0`, `x(δ(v)) ≤ 1` and `x(E[U]) ≤ ⌊|U|/2⌋` describing the matching
polytope is totally dual integral. The weight of a matching is written with its incidence vector
`edgeIncidence`, and the values of `z` off `𝒪(V)` do not matter. Sets of size one carry no edge
and give `⌊|U|/2⌋ = 0`, so leaving them out of `𝒪(V)` changes nothing.

The source states the theorem for nonnegative integer weights; the source does not state it for
weights with a negative entry.

Source: [A. Schrijver, *A Course in Combinatorial Optimization* (§5.4, Corollary 5.6c, p. 93, and
§5.5, Theorem 5.7, p. 94)][schrijver2017course]. -/
public theorem_wanted cunninghamMarsh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℤ) :
    ∃ (y : V → ℕ) (z : Finset V → ℕ),
      (∀ e : G.edgeSet, w e ≤ ∑ v ∈ univ.filter (fun v => v ∈ (e : Sym2 V)), (y v : ℤ) +
        ∑ U ∈ univ.filter (fun U : Finset V => Odd U.card ∧ 3 ≤ U.card ∧ (e : Sym2 V) ∈ U.sym2),
          (z U : ℤ)) ∧
      IsGreatest {s : ℝ | ∃ M : G.Subgraph, M.IsMatching ∧
          s = ∑ e, (w e : ℝ) * edgeIncidence G M e}
        ((∑ v, y v + ∑ U ∈ univ.filter (fun U : Finset V => Odd U.card ∧ 3 ≤ U.card),
          U.card / 2 * z U : ℕ) : ℝ)

end WantedExt.GraphTheory.CunninghamMarshWanted
