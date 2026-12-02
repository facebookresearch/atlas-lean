/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CIRCUIT SAT is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), CIRCUIT SATISFIABILITY; S. A. Cook, "The complexity of theorem-proving
procedures" (1971).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircuitSatDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

/-!
# CIRCUIT SAT is NP-complete

A circuit is a list of gates. Gate `0` is AND, `1` is OR, `2` is NOT (second input ignored and
unconstrained), `3` is the variable with the given index, `4` is constant true, `5` is constant
false (both inputs ignored and unconstrained). A gate's used inputs refer either to a variable
index (below the number of variables) or to an earlier gate (variable count plus gate index).
The question is whether some assignment to the variables makes the output of the last gate
true. The empty circuit has no output and is a no-instance.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from 3SAT (`Cslib.Complexity.Karp.sat3Dec`).
-/

/-- **CIRCUIT SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem_wanted circuitSat_mem_NP :
    circuitSatDec ∈ Cslib.Complexity.NP

/-- **3SAT reduces to CIRCUIT SAT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), CIRCUIT SATISFIABILITY; S. A.
Cook, "The complexity of theorem-proving procedures" (1971). -/
public theorem_wanted sat3Dec_polyManyOneRed_circuitSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec circuitSatDec

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
