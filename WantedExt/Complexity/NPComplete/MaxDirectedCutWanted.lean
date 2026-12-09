/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAX DIRECTED CUT is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition
(2000), problem MAXIMUM DIRECTED CUT (decision version);
J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48(4) (2001),
798-859, doi:10.1145/502090.502098 (Definition 2.7 and Theorem 8.3 in the author's
version);
M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1
(SIMPLE MAX CUT; M. R. Garey and D. S. Johnson, *Computers and Intractability*, W. H. Freeman
(1979), problem [ND16], comment).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

/-!
# MAX DIRECTED CUT is NP-complete

INSTANCE: a directed graph `G = (V, A)` and a positive integer `K`.
QUESTION: is there a partition of `V` into disjoint sets `V₁` and `V₂` such that the number of
arcs with start point in `V₁` and endpoint in `V₂` is at least `K`?

This is the decision version of MAXIMUM DIRECTED CUT of Crescenzi and Kann, the problem
Max-di-Cut of Håstad (Definition 2.7). Håstad (Theorem 8.3) proves that approximating Max-di-Cut
within a constant factor is NP-hard; the gap reduction behind it is a polynomial-time many-one
reduction to this decision problem. Hardness also follows from SIMPLE MAX CUT (Garey, Johnson
and Stockmeyer, 1976; `MaxCutDefs`): replacing every edge `{u, v}` of an undirected graph by
the two arcs `(u, v)` and `(v, u)` gives a loop-free digraph in which the arcs from `V₁` to `V₂`
are exactly one per edge between `V₁` and `V₂`. Membership in NP: the side of every endpoint of
an arc is a certificate; vertices on no arc do not affect the count, so the certificate stays
polynomial although the vertex count `n` is binary.

Directed graphs are given by arc lists without loops or repeated arcs, read as Mathlib
`Digraph`s on `Fin n` (as in `DirectedEliminationOrderingWanted`); a loop is never counted by a
cut, and the hardness instances above have none. The partition is given by the set `V₁` as a
`Finset (Fin n)`, with `V₂` its complement.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: vertex count `n` (vertices `Fin n`), arc list, and the bound `K`. -/
abbrev MaxDirectedCutInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The directed graph `G = (V, A)` of the instance on the vertices below `n`: an arc from `u` to
`v`, both below `n`, when `(u, v)` is listed. Pairs with an endpoint at least `n` give no arc,
and a listed pair `(u, u)` gives a loop. -/
def Graph (i : MaxDirectedCutInstance) : Digraph (Fin i.1) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ i.2.1

/-- Well-formedness of an instance: the arc list has no repeated arcs, no loops, and endpoints
in range, and `K` is positive. -/
def WellFormed (i : MaxDirectedCutInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧ 0 < i.2.2

open Classical in
/-- The number of arcs of `G` with start point in `V₁` and endpoint outside `V₁`. -/
noncomputable def cutSize (i : MaxDirectedCutInstance) (V₁ : Finset (Fin i.1)) : ℕ :=
  (Finset.univ.filter fun p : Fin i.1 × Fin i.1 =>
    (Graph i).Adj p.1 p.2 ∧ p.1 ∈ V₁ ∧ p.2 ∉ V₁).card

/-- Some partition of `V` into `V₁` and `V₂ = V \ V₁` has at least `K` arcs from `V₁` to
`V₂`. -/
def MaxDirectedCutFeasible (i : MaxDirectedCutInstance) : Prop :=
  ∃ V₁ : Finset (Fin i.1), i.2.2 ≤ cutSize i V₁

open Classical in
/-- MAX DIRECTED CUT as a decision problem over bitstrings. -/
noncomputable def maxDirectedCutDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxDirectedCutInstance) x with
  | some i => decide (WellFormed i ∧ MaxDirectedCutFeasible i)
  | none => false

/-- **MAX DIRECTED CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted maxDirectedCut_mem_NP :
    maxDirectedCutDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAX DIRECTED CUT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM DIRECTED CUT; Håstad (2001);
Garey, Johnson and Stockmeyer (1976). -/
public theorem_wanted satDec_polyManyOneRed_maxDirectedCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxDirectedCutDec

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
