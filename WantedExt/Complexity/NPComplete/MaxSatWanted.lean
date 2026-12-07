/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SATISFIABILITY is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), MAXIMUM SATISFIABILITY.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxSatDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

/-!
# MAXIMUM SATISFIABILITY is NP-complete

A CNF formula (clauses of any length) and a bound `K`. The question is whether some assignment
satisfies at least `K` clauses.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MAXIMUM SATISFIABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted maxSat_mem_NP :
    maxSatDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM SATISFIABILITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), MAXIMUM SATISFIABILITY. -/
public theorem_wanted satDec_polyManyOneRed_maxSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxSatDec

end MetaMathlibExt.Complexity.NPComplete.MaxSat
