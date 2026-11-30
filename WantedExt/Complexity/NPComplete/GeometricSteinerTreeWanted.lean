/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GEOMETRIC STEINER TREE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND13] GEOMETRIC
STEINER TREE;
M. R. Garey, R. L. Graham, and D. S. Johnson, "The complexity of computing
Steiner minimal trees", SIAM Journal on Applied Mathematics 32 (1977), 835-859,
doi:10.1137/0132072.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import WantedExt.Complexity.NPComplete.GeometricTravelingSalesmanWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree

/-!
# GEOMETRIC STEINER TREE is NP-complete

INSTANCE: a set `P ⊆ Z × Z` of points in the plane, and a positive integer `B`. QUESTION: is
there a finite set `Q ⊆ Z × Z` such that there is a spanning tree of total weight `B` or less
for the vertex set `P ∪ Q`, where the weight of an edge `{(x₁, y₁), (x₂, y₂)}` is the
discretized Euclidean length `⌈√((x₁ - x₂)² + (y₁ - y₂)²)⌉`?

The instance encoding, the point decoding `point` and the distance `discreteDist` are those of
`GeometricTravelingSalesmanWanted` (GJ [ND23]), which uses the same discretized Euclidean
metric. `P` is given as a list of points (repetitions do not change the set `points`), each
integer as a pair of naturals `(positive part, negative part)`. A spanning tree for `P ∪ Q` is a
`SimpleGraph` on the points of `P ∪ Q` that is a tree (Mathlib's `SimpleGraph.IsTree`), and its
weight is the sum of `edgeLength` over its edges. Coordinates and `B` use the canonical binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `geometricSteinerTreeDec` in `Cslib.Complexity.NP`,
and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to
`geometricSteinerTreeDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.
-/

open GeometricTravelingSalesman (point discreteDist)

/-- An instance: the points of `P` as `((x⁺, x⁻), (y⁺, y⁻))`, standing for
`(x⁺ - x⁻, y⁺ - y⁻)`, and the bound `B` (the encoding of GEOMETRIC TRAVELING SALESMAN). -/
abbrev GeometricSteinerTreeInstance :=
  GeometricTravelingSalesman.GeometricTravelingSalesmanInstance

/-- The set `P` of the instance. -/
def points (i : GeometricSteinerTreeInstance) : Finset (ℤ × ℤ) :=
  (i.1.map point).toFinset

/-- The discretized Euclidean distance is symmetric. -/
theorem discreteDist_comm (p q : ℤ × ℤ) : discreteDist p q = discreteDist q p := by
  unfold discreteDist
  rw [show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 by ring]

/-- The weight of an edge `{p, q}`: the discretized Euclidean distance `discreteDist p q`. -/
noncomputable def edgeLength : Sym2 (ℤ × ℤ) → ℕ :=
  Sym2.lift ⟨discreteDist, discreteDist_comm⟩

/-- Well-formedness of an instance: `0 < B`. -/
def WellFormed (i : GeometricSteinerTreeInstance) : Prop :=
  0 < i.2

open Classical in
/-- Some finite set `Q ⊆ Z × Z` and some spanning tree `T` of the points of `P ∪ Q` have total
edge weight at most `B`. -/
def GeometricSteinerTreeFeasible (i : GeometricSteinerTreeInstance) : Prop :=
  ∃ Q : Finset (ℤ × ℤ), ∃ T : SimpleGraph {x // x ∈ points i ∪ Q}, T.IsTree ∧
    ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ≤ i.2

open Classical in
/-- GEOMETRIC STEINER TREE as a decision problem over bitstrings. -/
noncomputable def geometricSteinerTreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GeometricSteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ GeometricSteinerTreeFeasible i)
  | none => false

/-- **GEOMETRIC STEINER TREE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted geometricSteinerTree_mem_NP :
    geometricSteinerTreeDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GEOMETRIC STEINER TREE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND13]; Garey, Graham, and
Johnson (1977). -/
public theorem_wanted satDec_polyManyOneRed_geometricSteinerTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geometricSteinerTreeDec

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
