/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM COVERAGE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), SET COVER: maximum
coverage with target `M = n` is exactly set cover (at most `K` sets covering all `n` elements).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumCoverageDefs
public import CSLibExt.Complexity.NPComplete.MaximumCoverageMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverage

/-!
# MAXIMUM COVERAGE is NP-complete

A universe of size `n`, a list of subsets, a bound `K` on the number of sets, and a target `M`.
The question is whether at most `K` subsets cover at least `M` universe elements.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `maximumCoverage_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.MaximumCoverageMemNP`.
-/

/-- **SAT reduces to MAXIMUM COVERAGE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET COVER: maximum coverage with target `M = n` is exactly set cover (at
most `K` sets covering all `n` elements). -/
public theorem_wanted satDec_polyManyOneRed_maximumCoverage :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCoverageDec

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverage
