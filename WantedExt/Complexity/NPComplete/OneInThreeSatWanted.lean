/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 1-IN-3-SAT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), ONE-IN-THREE 3-SAT; T. J. Schaefer, "The complexity of satisfiability
problems" (1978).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OneInThreeSatDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OneInThreeSat

/-!
# 1-IN-3-SAT is NP-complete

A 3-CNF formula: every clause has exactly three literals. The question is whether some
assignment makes exactly one literal true in every clause.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- **1-IN-3-SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted oneInThreeSat_mem_NP :
    oneInThreeSatDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to 1-IN-3-SAT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), ONE-IN-THREE 3-SAT; T. J.
Schaefer, "The complexity of satisfiability problems" (1978). -/
public theorem_wanted sat3Dec_polyManyOneRed_oneInThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec oneInThreeSatDec

end MetaMathlibExt.Complexity.NPComplete.OneInThreeSat
