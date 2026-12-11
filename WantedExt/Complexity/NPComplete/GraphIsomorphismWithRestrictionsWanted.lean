/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH ISOMORPHISM WITH RESTRICTIONS is NP-complete

Source:
A. Lubiw, "Some NP-complete problems similar to graph isomorphism", SIAM Journal on Computing
10 (1981), 11-21, doi:10.1137/0210002 (original not available here);
V. Arvind, J. Köbler, S. Kuhnert and J. Torán, "Finding small weight isomorphisms with
additional constraints is fixed-parameter tractable", IPEC 2017, LIPIcs 89 (2018), 2:1-2:13,
doi:10.4230/LIPIcs.IPEC.2017.2 (abstract: the problem statement quoted below, attributed to
Lubiw, "In the non-parameterized setting, all these problems are NP-complete").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

/-!
# GRAPH ISOMORPHISM WITH RESTRICTIONS is NP-complete

INSTANCE: graphs `X₁ = (V, E₁)` and `X₂ = (V, E₂)` and a set `R ⊆ V × V` of forbidden pairs.
QUESTION: is there an isomorphism `π` from `X₁` to `X₂` with `π(i) ≠ j` for all `(i, j) ∈ R`?

Arvind, Köbler, Kuhnert and Torán (abstract): "Lubiw showed that several variants of Graph
Isomorphism are NP-complete … One of these, called Isomorphism With Restrictions, is to decide
for two given graphs `X_1 = (V, E_1)` and `X_2 = (V, E_2)` and a subset `R ⊆ V × V` of forbidden
pairs whether there is an isomorphism `π` from `X_1` to `X_2` such that `i^π ≠ j` for all
`(i, j) ∈ R`."

The vertex set is `Fin n`; the two graphs are given by edge lists
(`Cslib.Complexity.Karp.edgeGraph`) and `R` by a list of pairs of vertices (a list with
repetitions describes the same set). An isomorphism is a Mathlib graph isomorphism
`Graph₁ i ≃g Graph₂ i`, and `π(i) ≠ j` for all `(i, j) ∈ R` says that no pair `(v, π v)` lies
in `R`. The vertex count is binary, so a whole permutation of `Fin n` is not a polynomial
certificate; but a vertex named neither in `E₁` nor as the first entry of a pair of `R` is
isolated in `X₁` and unrestricted, so it may be sent to any vertex isolated in `X₂` that is not
already used. A certificate is therefore `π` on the named vertices, checked to be injective,
adjacency-preserving in both directions among them, to avoid `R`, to hit every vertex that is
named in `E₂`, and to send every vertex not named in `E₁` to one not named in `E₂`; membership
in NP holds for this encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `graphIsomorphismWithRestrictionsDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `graphIsomorphismWithRestrictionsDec` from SAT (`Cslib.CookLevin.satDec`), which is already
proved NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT
turns the reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with
membership into NP-completeness.
-/

/-- **GRAPH ISOMORPHISM WITH RESTRICTIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted graphIsomorphismWithRestrictions_mem_NP :
    graphIsomorphismWithRestrictionsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH ISOMORPHISM WITH RESTRICTIONS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lubiw (1981). -/
public theorem_wanted satDec_polyManyOneRed_graphIsomorphismWithRestrictions :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphIsomorphismWithRestrictionsDec

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
