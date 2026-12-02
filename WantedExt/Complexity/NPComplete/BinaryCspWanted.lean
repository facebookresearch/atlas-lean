/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BINARY CONSTRAINT SATISFACTION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-
Completeness* (1979), CONSTRAINT SATISFACTION; R. Dechter, *Constraint Processing* (2003).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BinaryCspDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-!
# BINARY CONSTRAINT SATISFACTION is NP-complete

Variables with finite explicit domains, and binary constraints given by lists of allowed value
pairs. The question is whether there is an assignment giving every variable a value in its
domain and satisfying every constraint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **BINARY CONSTRAINT SATISFACTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted binaryCsp_mem_NP :
    binaryCspDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to BINARY CONSTRAINT SATISFACTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), CONSTRAINT SATISFACTION; R.
Dechter, *Constraint Processing* (2003). -/
public theorem_wanted satDec_polyManyOneRed_binaryCsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec binaryCspDec

end MetaMathlibExt.Complexity.NPComplete.BinaryCsp
