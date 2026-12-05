/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# INDEPENDENT SET on B₀-CPG graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, the problem
restricted here;
N. Champseix, E. Galby, A. Munaro and B. Ries, "CPG graphs: Some structural and hardness
results", Discrete Applied Mathematics 290 (2021), 17-35, doi:10.1016/j.dam.2020.11.018.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import WantedExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGWanted
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

/-!
# INDEPENDENT SET on B₀-CPG graphs is NP-complete

INSTANCE: a `B₀-CPG` graph `G = (V, E)`, and a positive integer `K ≤ |V|`.
QUESTION: does `G` contain an independent set of size `K` or more, that is, a subset `V' ⊆ V`
with `|V'| ≥ K` such that no two vertices of `V'` are joined by an edge in `E`?

This is INDEPENDENT SET ([GT20]) restricted to the class `B₀-CPG` (ISGCI `gc_1337`): contact
graphs of pairwise interiorly disjoint horizontal or vertical segments on a grid, two vertices
being adjacent exactly when their segments touch. The class is
`PartitionIntoCliquesBZeroCPG.IsBZeroCPG` from
`WantedExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGWanted` (see that module for the
segment encoding and the test for common interior points); the segment model is not part of the
input.

Champseix, Galby, Munaro and Ries show that Independent Set remains NP-hard for `B₀-CPG` graphs
(abstract: "Independent Set and Clique Cover remain NP-hard for B₀-CPG graphs"); their
reduction outputs `B₀-CPG` graphs, so it is a reduction to this problem. Membership in NP: the
vertex count `n` is written in binary, so the vertices occurring in no listed edge (isolated
vertices) may be exponentially many and are not listed in the certificate. An isolated vertex can
be added to or removed from a `B₀-CPG` model without affecting the other segments (as a unit
segment outside the bounding box of all others), so `G` is `B₀-CPG` exactly when its subgraph
`G'` induced on the vertices occurring in edges is, and the independence number of `G` is that of
`G'` plus the number of isolated vertices. The certificate is a segment model of `G'`, with
endpoints compressed to their ranks among all endpoint coordinates (this changes no contact and no
interior intersection), and an independent set `S'` of `G'` with
`|S'| + (n - |V(G')|) ≥ K`; it has size polynomial in the edge list and is checked in polynomial
time in the input length.

The instance, the graph and the question follow
`WantedExt.Complexity.NPComplete.TriangleFreeIndependentSetWanted`: a vertex count `n`
(vertices `Fin n`), an edge list and the bound `K`; the independent set is a `Finset` whose
coercion is Mathlib's `SimpleGraph.IsIndepSet`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `independentSetBZeroCPGDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `independentSetBZeroCPGDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev IndependentSetBZeroCPGInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : IndependentSetBZeroCPGInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`, the graph
is a `B₀-CPG` graph, and `0 < K ≤ |V|`. -/
def WellFormed (i : IndependentSetBZeroCPGInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    PartitionIntoCliquesBZeroCPG.IsBZeroCPG (Graph i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

/-- Some set of at least `K` vertices contains no two adjacent vertices. -/
def IndependentSetBZeroCPGFeasible (i : IndependentSetBZeroCPGInstance) : Prop :=
  ∃ s : Finset (Fin i.1), i.2.2 ≤ s.card ∧ (Graph i).IsIndepSet (s : Set (Fin i.1))

open Classical in
/-- INDEPENDENT SET on B₀-CPG graphs as a decision problem over bitstrings. -/
noncomputable def independentSetBZeroCPGDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IndependentSetBZeroCPGInstance) x with
  | some i => decide (WellFormed i ∧ IndependentSetBZeroCPGFeasible i)
  | none => false

/-- **INDEPENDENT SET on B₀-CPG graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted independentSetBZeroCPG_mem_NP :
    independentSetBZeroCPGDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to INDEPENDENT SET on B₀-CPG graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT20]; Champseix, Galby, Munaro
and Ries (2021). -/
public theorem_wanted satDec_polyManyOneRed_independentSetBZeroCPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetBZeroCPGDec

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG
