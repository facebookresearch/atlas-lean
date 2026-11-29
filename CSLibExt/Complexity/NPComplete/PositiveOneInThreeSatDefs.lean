/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# POSITIVE ONE-IN-THREE 3SAT: definitions

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO4] ONE-IN-THREE 3SAT (comment:
remains NP-complete if no clause contains a negated literal);
T. J. Schaefer, "The complexity of satisfiability problems", Proc. 10th Annual ACM Symposium on
Theory of Computing (STOC 1978), 216-226, doi:10.1145/800133.804350.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs

/-!
# POSITIVE ONE-IN-THREE 3SAT: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.PositiveOneInThreeSatWanted` uses, moved here from that module so
that its proof can import them from `CSLibExt`.

INSTANCE: a set `U` of variables and a collection `C` of clauses over `U` such that each clause
has three literals and no clause contains a negated literal. QUESTION: is there a truth
assignment for `U` such that each clause in `C` has exactly one true literal?

This is the restriction of ONE-IN-THREE 3SAT ([LO4], `OneInThreeSatDefs`) to clauses without
negated literals: Schaefer's ONE-IN-THREE SATISFIABILITY, "whether an arbitrary conjunction of
clauses of the form `R(x, y, z)` is satisfiable", where `R(x, y, z)` holds iff exactly one of
`x, y, z` is true. The instance type and the question are the parent's
(`OneInThreeSat.OneInThreeSatInstance`, `OneInThreeSat.OneInThreeSatFeasible`); `WellFormed` is
the parent's plus the restriction. In `Cslib.Logic.LegacyPL.CNF` a literal `(x, b)` is true under
`t` iff `t x = b`, so a positive literal is `(x, true)`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO4] ONE-IN-THREE 3SAT (comment:
remains NP-complete if no clause contains a negated literal);
T. J. Schaefer, "The complexity of satisfiability problems", Proc. 10th Annual ACM Symposium on
Theory of Computing (STOC 1978), 216-226, doi:10.1145/800133.804350.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PositiveOneInThreeSat

/-- Well-formedness of an instance: the parent's (three literals per clause, variables `< n`),
and every literal is positive. -/
def WellFormed (i : OneInThreeSat.OneInThreeSatInstance) : Prop :=
  OneInThreeSat.WellFormed i ∧ ∀ clause ∈ i.2, ∀ l ∈ clause, l.2 = true

open Classical in
/-- POSITIVE ONE-IN-THREE 3SAT as a decision problem over bitstrings. -/
noncomputable def positiveOneInThreeSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := OneInThreeSat.OneInThreeSatInstance) x with
  | some i => decide (WellFormed i ∧ OneInThreeSat.OneInThreeSatFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PositiveOneInThreeSat
