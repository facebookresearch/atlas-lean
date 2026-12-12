/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MONOCHROMATIC TRIANGLE is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT6] MONOCHROMATIC
TRIANGLE (credited there to S. A. Burr, 1976, unpublished);
M. Schaefer, "Graph Ramsey theory and the polynomial hierarchy", Journal of
Computer and System Sciences 62 (2001), 290-322, doi:10.1006/jcss.2000.1729
(pp. 291-292: Burr's result for `G = H = K₃`, as recorded in [GT6]).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonochromaticTriangleDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

/-!
# MONOCHROMATIC TRIANGLE is NP-complete

INSTANCE: a graph `G = (V, E)`. QUESTION: is there a partition of `E` into two disjoint sets
`E₁, E₂` such that neither `G₁ = (V, E₁)` nor `G₂ = (V, E₂)` contains a triangle?

The partition is given by the subgraph `G₁ ≤ G` with edge set `E₁`; then `G₂ = G \ G₁` has edge
set `E₂ = E \ E₁`. "Contains no triangle" is Mathlib's `CliqueFree 3`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MONOCHROMATIC TRIANGLE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted monochromaticTriangle_mem_NP :
    monochromaticTriangleDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MONOCHROMATIC TRIANGLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT6] (S. A. Burr, 1976). -/
public theorem_wanted satDec_polyManyOneRed_monochromaticTriangle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monochromaticTriangleDec

end MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle
