/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PLANAR POSITIVE ONE-IN-THREE 3SAT: definitions

Source:
C. Moore and J. M. Robson, "Hard tiling problems with simple tiles", Discrete and Computational
Geometry 26 (2001), 573-590, doi:10.1007/s00454-001-0047-6 (arXiv:math/0003039), Section 3.1:
"Planar Monotone 1-in-3 SAT is NP-complete" (credited there to P. Laroche, "Planar 1-in-3
satisfiability is NP-complete", ASMICS Workshop on Tilings, ENS Lyon, 1992), and NP-complete
even when every variable occurs exactly three times.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import CSLibExt.Complexity.NPComplete.PlanarThreeSatDefs
public import CSLibExt.Complexity.NPComplete.PositiveOneInThreeSatDefs

/-!
# PLANAR POSITIVE ONE-IN-THREE 3SAT: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.PlanarPositiveOneInThreeSatWanted` uses, moved here from that
module so that its proof can import them from `CSLibExt`.

INSTANCE: a set `U` of variables and a collection `C` of clauses over `U`, each with three
literals and none negated, such that the graph with a vertex for each variable and each clause,
and an edge joining each clause to each variable appearing in it, is planar. QUESTION: is there a
truth assignment for `U` such that each clause in `C` has exactly one true literal?

This is POSITIVE ONE-IN-THREE 3SAT (`PositiveOneInThreeSatDefs`) restricted to instances whose
variable-clause graph is planar (Moore and Robson's "Planar Monotone 1-in-3 SAT"). The instance
type and the question are those of ONE-IN-THREE 3SAT (`OneInThreeSatDefs`); `WellFormed` is
POSITIVE ONE-IN-THREE 3SAT's plus planarity of the variable-clause graph, which is PLANAR 3SAT's
`PlanarThreeSat.IncidenceGraph` (`WantedExt.Complexity.NPComplete.PlanarThreeSatWanted`, on the
same instance type): a vertex `Sum.inl u` per variable and `Sum.inr c` per clause, with `u` and
`c` adjacent exactly when some literal of `c` has variable `u`. Planarity is the repository's
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing, which by Fáry's theorem exists
exactly for the planar finite simple graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
C. Moore and J. M. Robson, "Hard tiling problems with simple tiles", Discrete and Computational
Geometry 26 (2001), 573-590, doi:10.1007/s00454-001-0047-6 (arXiv:math/0003039), Section 3.1:
"Planar Monotone 1-in-3 SAT is NP-complete" (credited there to P. Laroche, "Planar 1-in-3
satisfiability is NP-complete", ASMICS Workshop on Tilings, ENS Lyon, 1992), and NP-complete
even when every variable occurs exactly three times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat

open MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
  (OneInThreeSatInstance OneInThreeSatFeasible)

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

end MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat
