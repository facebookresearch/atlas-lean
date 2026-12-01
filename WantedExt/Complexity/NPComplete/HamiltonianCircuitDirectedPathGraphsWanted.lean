/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT37] HAMILTONIAN CIRCUIT, the problem
restricted here;
G. Narasimhan, "A note on the Hamiltonian circuit problem on directed path graphs", Information
Processing Letters 32 (1989), 167-170, doi:10.1016/0020-0190(89)90038-0;
C. L. Monma and V. K. Wei, "Intersection graphs of paths in a tree", Journal of Combinatorial
Theory, Series B 41 (1986), 141-181, doi:10.1016/0095-8956(86)90042-1 (the class).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

/-!
# HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS is NP-complete

INSTANCE: a directed path graph `G = (V, E)`: the vertex intersection graph of a family of directed
paths in a tree with oriented edges (ISGCI class `gc_175`; the tree may or may not have a root, i.e.
its orientation is arbitrary).
QUESTION: does `G` contain a Hamiltonian circuit, i.e. a simple cycle through every vertex?

Narasimhan proves HAMILTONIAN CIRCUIT (and HAMILTONIAN PATH) NP-complete on directed path graphs,
the class of Monma and Wei (their `DV`), answering the question left open by Bertossi and
Bonuccelli's result for undirected path graphs. Membership in NP is immediate (the circuit is a
certificate).

The instance, the graph and the question are those of HAMILTONIAN CIRCUIT
(`HamiltonianCycleUndirectedDefs`), reused unchanged: a vertex count `n` and an edge list on
`Fin n` (`HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance`,
`HamiltonianCycleUndirected.Graph`), the parent's well-formedness
(`HamiltonianCycleUndirected.WellFormed`: `0 < n` and a simple edge list), and the question
`HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible` (`3 ≤ n` and Mathlib's
`SimpleGraph.IsHamiltonian`: a cycle through every vertex). The restriction adds that the graph is a
directed path graph (`IsDirectedPathGraph`): there are a finite tree `T` (Mathlib's
`SimpleGraph.IsTree`) on `Fin m`, an orientation `D` of its edges (MathlibExt's
`SimpleGraph.IsOrientation`: `D` relates only adjacent vertices and orients every edge `xy` of `T`
exactly one way, `D x y` or `D y x`), and for every vertex `v` of `G` the vertex set `P v` of a path
of `T` all of whose edges are traversed along their orientation, such that two distinct vertices are
adjacent in `G` exactly when their paths share a vertex of `T`. This follows
`DominatingSetUndirectedPathGraphsWanted.IsUndirectedPathGraph`, adding the orientation; a path may
consist of a single tree vertex.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `hamiltonianCircuitDirectedPathGraphsDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `hamiltonianCircuitDirectedPathGraphsDec` from SAT (`Cslib.CookLevin.satDec`), which is already
proved NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT
turns the reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with
membership into NP-completeness.
-/

/-- `G` is a directed path graph: for some tree `T` on `Fin m` and some orientation `D` of its
edges (MathlibExt's `SimpleGraph.IsOrientation`), each vertex `v` of `G` has the vertex set `P v`
of a path of `T` whose edges all follow `D`, and distinct vertices are adjacent in `G` exactly when
their paths share a vertex. -/
def IsDirectedPathGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (D : Fin m → Fin m → Prop), T.IsTree ∧
    T.IsOrientation D ∧
    ∃ P : Fin n → Finset (Fin m),
      (∀ v, ∃ (a b : Fin m) (p : T.Walk a b), p.IsPath ∧ (∀ d ∈ p.darts, D d.fst d.snd) ∧
        p.support.toFinset = P v) ∧
      ∀ u v, u ≠ v → (G.Adj u v ↔ (P u ∩ P v).Nonempty)

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance (`0 < n`, simple
edge list) whose graph is a directed path graph. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧ IsDirectedPathGraph (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitDirectedPathGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

/-- **HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted hamiltonianCircuitDirectedPathGraphs_mem_NP :
    hamiltonianCircuitDirectedPathGraphsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN CIRCUIT ON DIRECTED PATH GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT37]; Narasimhan (1989). -/
public theorem_wanted satDec_polyManyOneRed_hamiltonianCircuitDirectedPathGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitDirectedPathGraphsDec

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs
