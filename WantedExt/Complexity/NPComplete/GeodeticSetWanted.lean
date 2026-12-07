/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GEODETIC SET is NP-complete

Source:
M. Atici, "Computational complexity of geodetic set", International Journal of Computer
Mathematics 79(5) (2002), 587-591, doi:10.1080/00207160210954.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeodeticSetDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeodeticSet

/-!
# GEODETIC SET is NP-complete

INSTANCE: a connected graph `G = (V, E)` (finite, simple, undirected) and a positive integer
`K`.
QUESTION: is there a set `S ⊆ V` with `|S| ≤ K` such that every vertex lies on some shortest
path between two vertices of `S`?

A vertex `x` lies on a shortest `u`-`v` path when some walk from `u` to `v` of length
`G.dist u v` (Mathlib's distance; the graph is connected) passes through `x`; a shortest walk is
a path. The two vertices of `S` may coincide, so every vertex of `S` is covered by its own
trivial path.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **GEODETIC SET belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted geodeticSet_mem_NP :
    geodeticSetDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to GEODETIC SET.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Atici (2002). -/
public theorem_wanted satDec_polyManyOneRed_geodeticSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geodeticSetDec

end MetaMathlibExt.Complexity.NPComplete.GeodeticSet
