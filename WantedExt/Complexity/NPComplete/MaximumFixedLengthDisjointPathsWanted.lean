/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM FIXED-LENGTH DISJOINT PATHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND42] MAXIMUM FIXED-LENGTH
DISJOINT PATHS;
A. Itai, Y. Perl and Y. Shiloach, "The complexity of finding maximum disjoint paths with
length constraints", Networks 12 (1982), 277-286, doi:10.1002/net.3230120306.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS is NP-complete

INSTANCE: a graph `G = (V, E)`, specified vertices `s` and `t`, and positive integers
`J, K ≤ |V|`. QUESTION: does `G` contain `J` or more mutually vertex-disjoint paths from `s` to
`t`, each involving exactly `K` edges?

Paths from `s` to `t` are Mathlib `SimpleGraph.Walk`s with `SimpleGraph.Walk.IsPath`, and
"involving exactly `K` edges" is `SimpleGraph.Walk.length = K`. "Mutually vertex-disjoint"
paths between the same two vertices share only their endpoints `s` and `t`; this is MathlibExt's
`SimpleGraph.InternallyDisjoint`, required for every pair of distinct paths. The paths are also
required to be distinct (`Function.Injective`): two copies of the single edge `{s, t}` share no
inner vertex, but they are one path. `J` or more such paths exist iff `J` of them do, so the
family is indexed by `Fin J`. Itai, Perl and Shiloach take `s` and `t` distinct.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted maximumFixedLengthDisjointPaths_mem_NP :
    maximumFixedLengthDisjointPathsDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MAXIMUM FIXED-LENGTH DISJOINT PATHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND42]; Itai, Perl and Shiloach
(1982). -/
public theorem_wanted satDec_polyManyOneRed_maximumFixedLengthDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumFixedLengthDisjointPathsDec

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
