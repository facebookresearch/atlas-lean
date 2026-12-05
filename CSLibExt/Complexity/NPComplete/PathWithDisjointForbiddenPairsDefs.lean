/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.NPComplete.PathWithForbiddenPairsDefs

/-!
# PATH WITH FORBIDDEN PAIRS with disjoint pairs, on acyclic digraphs of in- and out-degree
at most 2: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.PathWithDisjointForbiddenPairsWanted` use, moved here so that their
proofs can import them.

INSTANCE: a directed graph `G = (V, A)` that is acyclic and has no vertex of in-degree or
out-degree exceeding 2, specified vertices `s, t ∈ V`, and a collection
`C = {(a₁, b₁), ..., (aₙ, bₙ)}` of pairwise disjoint pairs of vertices from `V`. QUESTION: is
there a directed path from `s` to `t` in `G` that contains at most one vertex from each pair
in `C`?

This is the restriction of PATH WITH FORBIDDEN PAIRS ([GT54],
`PathWithForbiddenPairsWanted`) named in the entry's comment: the vertex-pair problem with all
three restrictions together (Garey and Johnson state disjointness as holding in addition to
acyclicity and the degree bound, "Both problems remain NP-complete even if ..."). The instance
type, `PathWithForbiddenPairs.WellFormed` and
`PathWithForbiddenPairs.PathWithForbiddenPairsFeasible` are the parent's, unchanged;
`WellFormed` adds the three restrictions:

* acyclic: no vertex reaches itself along one or more arcs (`Relation.TransGen`, as in
  `CodeGenerationOnAOneRegisterMachineWanted`);
* degree: each vertex `v` has at most 2 distinct in-neighbours `u` (`(u, v)` an arc) and at
  most 2 distinct out-neighbours, counted as sets so that a repeated arc in the list is one
  arc;
* disjoint pairs: any two pairs at different positions of the list share no vertex.

The arc-pair variant in the same comment is a different problem and is not stated here.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT54] PATH WITH FORBIDDEN PAIRS,
p. 203 (comment: "Remains NP-complete even if `G` is acyclic with no in- or out-degree
exceeding 2. [...] Both problems remain NP-complete even if all the given pairs are required
to be disjoint.");
H. N. Gabow, S. N. Maheshwari and L. J. Osterweil, "On two problems in the generation of
program test paths", IEEE Transactions on Software Engineering SE-2 (1976), 227-231,
doi:10.1109/TSE.1976.233819.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathWithDisjointForbiddenPairs

/-- Well-formedness of an instance: the parent's (arcs, `s`, `t` and pairs use vertices below
`m`), the digraph is acyclic, every vertex has at most 2 distinct in-neighbours and at most 2
distinct out-neighbours, and the pairs are pairwise disjoint. -/
def WellFormed (i : PathWithForbiddenPairs.PathWithForbiddenPairsInstance) : Prop :=
  PathWithForbiddenPairs.WellFormed i ∧
    (∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ i.2.1) v v) ∧
    (∀ v, ((Finset.range i.1).filter fun u => (u, v) ∈ i.2.1).card ≤ 2 ∧
      ((Finset.range i.1).filter fun w => (v, w) ∈ i.2.1).card ≤ 2) ∧
    i.2.2.2.2.Pairwise fun c d => c.1 ≠ d.1 ∧ c.1 ≠ d.2 ∧ c.2 ≠ d.1 ∧ c.2 ≠ d.2

open Classical in
/-- PATH WITH FORBIDDEN PAIRS with disjoint pairs on acyclic digraphs of in- and out-degree at
most 2, as a decision problem over bitstrings. -/
noncomputable def pathWithDisjointForbiddenPairsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathWithForbiddenPairs.PathWithForbiddenPairsInstance) x with
  | some i => decide (WellFormed i ∧ PathWithForbiddenPairs.PathWithForbiddenPairsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PathWithDisjointForbiddenPairs
