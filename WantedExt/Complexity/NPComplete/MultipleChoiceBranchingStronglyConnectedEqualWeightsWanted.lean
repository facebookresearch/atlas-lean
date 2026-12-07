/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE BRANCHING, p. 208,
comment: "Remains NP-complete even if G is strongly connected and all weights are equal" (the
entry's reference is [Garey and Johnson, ——], unpublished; transformation from 3SAT).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
  (MultipleChoiceBranchingInstance MultipleChoiceBranchingFeasible)

/-!
# MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights is NP-complete

INSTANCE: a strongly connected directed graph `G = (V, A)`, a weight `w(a) ∈ Z⁺` for each arc
`a ∈ A`, all weights equal, a partition of `A` into disjoint sets `A₁, A₂, …, A_m`, and a
positive integer `K`.
QUESTION: is there a subset `A' ⊆ A` with `∑_{a ∈ A'} w(a) ≥ K` such that no two arcs in `A'`
enter the same vertex, `A'` contains no cycles, and `A'` contains at most one arc from each of
the `Aᵢ`, `1 ≤ i ≤ m`?

The instance, `WellFormed` (arcs `(u, v, w, class)` on `{0, …, n - 1}` without loops or
repeated arcs, positive weights, `0 < K`) and the question are those of
`MultipleChoiceBranchingWanted` ([ND11]). This module adds to well-formedness:

* strong connectivity: every vertex `u < n` reaches every vertex `v < n` along arcs
  (`Relation.ReflTransGen` of the arc relation, the relation whose `TransGen` the parent uses
  for cycles);
* equal weights: any two arcs have the same weight.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

/-- **MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal weights belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted multipleChoiceBranchingStronglyConnectedEqualWeights_mem_NP :
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to MULTIPLE CHOICE BRANCHING on strongly connected digraphs with equal
weights.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND11], comment. -/
public theorem_wanted sat3Dec_polyManyOneRed_multipleChoiceBranchingStronglyConnectedEqualWeights :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec multipleChoiceBranchingStronglyConnectedEqualWeightsDec

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
