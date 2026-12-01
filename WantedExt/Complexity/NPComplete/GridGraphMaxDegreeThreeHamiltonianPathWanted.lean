/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

Source:
C. H. Papadimitriou and U. V. Vazirani, "On two geometric problems related to the travelling
salesman problem", Journal of Algorithms 5 (1984), 231-246, doi:10.1016/0196-6774(84)90029-4;
A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM
Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent
problem);
ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1114` (grid graph ∩
maximum degree 3), problem Hamiltonian path: NP-complete (Papadimitriou and Vazirani 1984).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import WantedExt.Complexity.NPComplete.GridGraphHamiltonianCircuitWanted
public import WantedExt.Complexity.NPComplete.HamiltonianPathUndirectedWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath

open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance toHamiltonianInstance)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedFeasible)

/-!
# HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

INSTANCE: a finite nonempty set `V` of points of `ℤ²` whose grid graph `G` (an edge between two
points exactly when they are at Euclidean distance `1`) has maximum degree at most `3`.
QUESTION: does `G` contain a Hamiltonian path, i.e. a simple path through every vertex (the
endpoints are not specified)?

This is HAMILTONIAN PATH on the ISGCI class `gc_1114` (grid graph ∩ maximum degree 3). A grid graph
is a finite node-induced subgraph of the infinite grid (Itai, Papadimitriou and
Szwarcfiter). The instance, its well-formedness and the grid graph are those of
`WantedExt.Complexity.NPComplete.GridGraphHamiltonianCircuitWanted`: the listed points of `ℤ²`,
pairwise distinct, and `GridGraphHamiltonianCircuit.toHamiltonianInstance`, the graph on the
points whose edges join points at distance `1` (adjacency in MathlibExt's
`StatMech.Lattice.hypercubicLattice 2`). The question is HAMILTONIAN PATH
(`HamiltonianPathUndirectedWanted`, [GT39]) on that graph: its `WellFormed` (at least one
vertex; the grid edge list is always simple) and `HamiltonianPathUndirectedFeasible` are reused
unchanged.
The degree bound is added to well-formedness with Mathlib's `SimpleGraph.degree`.

Papadimitriou and Vazirani prove HAMILTONIAN PATH NP-complete on grid graphs of maximum degree
`3` (strengthening Itai, Papadimitriou and Szwarcfiter), and use it to show the Euclidean
degree-3 minimum spanning tree problem NP-hard.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `gridGraphMaxDegreeThreeHamiltonianPathDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `gridGraphMaxDegreeThreeHamiltonianPathDec` from SAT (`Cslib.CookLevin.satDec`), which is already
proved NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT
turns the reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with
membership into NP-completeness.
-/

open Classical in
/-- Well-formedness of an instance: the listed points are pairwise distinct, the grid graph is a
well-formed HAMILTONIAN PATH instance (at least one point), and every point has at most `3`
neighbours in it. -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i) ∧
    ∀ v, (HamiltonianPathUndirected.Graph (toHamiltonianInstance i)).degree v ≤ 3

open Classical in
/-- HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 as a decision problem over bitstrings. -/
noncomputable def gridGraphMaxDegreeThreeHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i))
  | none => false

/-- **HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted gridGraphMaxDegreeThreeHamiltonianPath_mem_NP :
    gridGraphMaxDegreeThreeHamiltonianPathDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAMILTONIAN PATH IN GRID GRAPHS OF MAXIMUM DEGREE 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Papadimitriou and Vazirani (1984); Itai, Papadimitriou and
Szwarcfiter (1982); ISGCI (`gc_1114`); Garey and Johnson (1979), [GT39]. -/
public theorem_wanted satDec_polyManyOneRed_gridGraphMaxDegreeThreeHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec gridGraphMaxDegreeThreeHamiltonianPathDec

end MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath
