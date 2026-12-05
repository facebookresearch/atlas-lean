/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CIRCUIT on chordal graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT;
H. Müller, "Hamiltonian circuits in chordal bipartite graphs", Discrete Mathematics 156 (1996),
291-298, doi:10.1016/0012-365X(95)00057-4;
A. A. Bertossi and M. A. Bonuccelli, "Hamiltonian circuits in interval graph generalizations",
Information Processing Letters 23 (1986), 195-200, doi:10.1016/0020-0190(86)90135-3;
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for the
21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-!
# HAMILTONIAN CIRCUIT on chordal graphs is NP-complete

INSTANCE: a chordal graph `G = (V, E)`, that is, a graph in which every cycle of length at least
`4` has a chord.
QUESTION: does `G` contain a Hamiltonian circuit?

This is HAMILTONIAN CIRCUIT (Garey and Johnson [GT37]) restricted to chordal graphs. Müller
(1996, abstract) proves it NP-complete on chordal bipartite graphs and adds: "As a corollary,
HAMILTONIAN CIRCUIT is NP-complete for strongly chordal split graphs" (recorded with this quote by
`StronglyChordalSplitHamiltonianPathWanted`). Bertossi and Bonuccelli prove it NP-complete on
undirected path graphs (`UndirectedPathGraphHamiltonianCircuitWanted`). Strongly chordal split
graphs and undirected path graphs are chordal, so the chordal case follows. de Figueiredo,
de Melo, Sasaki and Silva (Table 1, row CHORDAL, column HAM CIR) list the problem as
NP-complete, citing Müller (1996).

The instance, its well-formedness and the question are those of
`CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs` ([GT37]: a simple graph on
`Fin n`, `n > 0`, given by an edge list; `HamiltonianCycleUndirectedFeasible` asks for at least
three vertices and Mathlib's `SimpleGraph.IsHamiltonian`). The restriction adds that the graph is
chordal, stated as in `PathwidthChordalGraphsWanted` and `DominatingSetChordalGraphsWanted`: no
cycle graph `Cₖ` with `k ≥ 4` is an induced subgraph (Mathlib's `SimpleGraph.cycleGraph` and
`SimpleGraph.IsIndContained`; a cycle has a chord exactly when its vertices do not induce a cycle
graph).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hamiltonianCircuitChordalGraphsDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `hamiltonianCircuitChordalGraphsDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance whose graph is
chordal (no induced cycle of length at least `4`). -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    ∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on chordal graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitChordalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

/-- **HAMILTONIAN CIRCUIT on chordal graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianCircuitChordalGraphs_mem_NP :
    hamiltonianCircuitChordalGraphsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN CIRCUIT on chordal graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Müller (1996); Bertossi
and Bonuccelli (1986). -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianCircuitChordalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitChordalGraphsDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs
