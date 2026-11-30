/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH THICKNESS 2 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN3];
A. Mansfield, "Determining the thickness of graphs is NP-hard", Mathematical Proceedings of the
Cambridge Philosophical Society 93 (1983), 9-23, doi:10.1017/S030500410006028X.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.GraphThicknessWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

/-!
# GRAPH THICKNESS 2 is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: does `G` have thickness two or less, i.e., can `E` be
partitioned into two sets `E₁, E₂` such that each subgraph `Gᵢ = (V, Eᵢ)` is planar? Mansfield
proves this NP-complete, answering Garey and Johnson's open problem.

This is GRAPH THICKNESS (`WantedExt.Complexity.NPComplete.GraphThicknessWanted`) with the bound
fixed at `K = 2` instead of being part of the instance: the question and the well-formedness
conditions are that module's, applied to the instance `(n, E, 2)` (`withBound`). Planarity is
the shared MathlibExt predicate `SimpleGraph.IsPlanar` used there.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `graphThicknessTwoDec` in `Cslib.Complexity.NP`,
and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to
`graphThicknessTwoDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction into
NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into NP-completeness.
-/

/-- An instance: vertex count `n` (vertices `Fin n`) and edge list. -/
abbrev GraphThicknessTwoInstance := ℕ × List (ℕ × ℕ)

/-- The GRAPH THICKNESS instance with the same graph and bound `K = 2`. -/
def withBound (i : GraphThicknessTwoInstance) : GraphThickness.GraphThicknessInstance :=
  (i.1, i.2, 2)

open Classical in
/-- GRAPH THICKNESS 2 as a decision problem over bitstrings. -/
noncomputable def graphThicknessTwoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphThicknessTwoInstance) x with
  | some i => decide (GraphThickness.WellFormed (withBound i) ∧
      GraphThickness.GraphThicknessFeasible (withBound i))
  | none => false

/-- **GRAPH THICKNESS 2 belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted graphThicknessTwo_mem_NP :
    graphThicknessTwoDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GRAPH THICKNESS 2.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Mansfield (1983); Garey and Johnson (1979) list the
problem as open problem [OPEN3]. -/
public theorem_wanted satDec_polyManyOneRed_graphThicknessTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphThicknessTwoDec

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
