/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete

Source:
C. Moore and J. M. Robson, "Hard tiling problems with simple tiles", Discrete and Computational
Geometry 26 (2001), 573-590, doi:10.1007/s00454-001-0047-6 (arXiv:math/0003039), Section 3.1:
"Planar Monotone 1-in-3 SAT is NP-complete" (credited there to P. Laroche, "Planar 1-in-3
satisfiability is NP-complete", ASMICS Workshop on Tilings, ENS Lyon, 1992), and NP-complete
even when every variable occurs exactly three times.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import WantedExt.Complexity.NPComplete.PlanarThreeSatWanted
public import WantedExt.Complexity.NPComplete.PositiveOneInThreeSatWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat

open MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
  (OneInThreeSatInstance OneInThreeSatFeasible)

/-!
# PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete

INSTANCE: a set `U` of variables and a collection `C` of clauses over `U`, each with three
literals and none negated, such that the graph with a vertex for each variable and each clause,
and an edge joining each clause to each variable appearing in it, is planar. QUESTION: is there a
truth assignment for `U` such that each clause in `C` has exactly one true literal?

This is POSITIVE ONE-IN-THREE 3SAT (`PositiveOneInThreeSatWanted`) restricted to instances whose
variable-clause graph is planar (Moore and Robson's "Planar Monotone 1-in-3 SAT"). The instance
type and the question are those of ONE-IN-THREE 3SAT (`OneInThreeSatWanted`); `WellFormed` is
POSITIVE ONE-IN-THREE 3SAT's plus planarity of the variable-clause graph, which is PLANAR 3SAT's
`PlanarThreeSat.IncidenceGraph` (`WantedExt.Complexity.NPComplete.PlanarThreeSatWanted`, on the
same instance type): a vertex `Sum.inl u` per variable and `Sum.inr c` per clause, with `u` and
`c` adjacent exactly when some literal of `c` has variable `u`. Planarity is the repository's
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing, which by Fáry's theorem exists
exactly for the planar finite simple graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- Well-formedness of an instance: it is well-formed for POSITIVE ONE-IN-THREE 3SAT (three
literals per clause, variables `< n`, no negated literal), and the variable-clause graph is
planar. -/
def WellFormed (i : OneInThreeSatInstance) : Prop :=
  PositiveOneInThreeSat.WellFormed i ∧ (PlanarThreeSat.IncidenceGraph i).IsPlanar

open Classical in
/-- PLANAR POSITIVE ONE-IN-THREE 3SAT as a decision problem over bitstrings. -/
noncomputable def planarPositiveOneInThreeSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OneInThreeSatInstance) x with
  | some i => decide (WellFormed i ∧ OneInThreeSatFeasible i)
  | none => false

/-- **PLANAR POSITIVE ONE-IN-THREE 3SAT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted planarPositiveOneInThreeSat_mem_NP :
    planarPositiveOneInThreeSatDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PLANAR POSITIVE ONE-IN-THREE 3SAT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Moore and Robson (2001), Section 3.1 (Laroche, 1992). -/
public theorem_wanted satDec_polyManyOneRed_planarPositiveOneInThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarPositiveOneInThreeSatDec

end MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat
