/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# D-VECTOR COVERING is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition
(2000), problem MAXIMUM D-VECTOR COVERING (decision version);
S. F. Assmann, D. S. Johnson, D. J. Kleitman and J. Y.-T. Leung, "On a dual version of the
one-dimensional bin packing problem", Journal of Algorithms 5(4) (1984), 502-525,
doi:10.1016/0196-6774(84)90004-x (bin covering, the case `d = 1`; the paper was not available,
and its NP-hardness result is the one recorded by J. Csirik, J. B. G. Frenk, M. Labbé and
S. Zhang, "Two simple algorithms for bin covering", Acta Cybernetica 14(1) (1999), 13-25).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DVectorCoveringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DVectorCovering

/-!
# D-VECTOR COVERING is NP-complete

INSTANCE: a positive integer `d`, a finite list `X = (x₁, …, x_N)` of vectors in `[0, 1]^d`
with rational components (repetitions allowed), and a positive integer `K`.
QUESTION: is there a partition of the positions `{1, …, N}` of `X` into subsets `S₁, …, Sₘ` such
that at least `K` of them are unit covers, where `S` is a unit cover if, for every `i ≤ d`, the
sum of the `i`-th components of the vectors `x_j`, `j ∈ S`, is at least `1`?

This is the decision version of MAXIMUM D-VECTOR COVERING of Crescenzi and Kann. The
dimension `d` is part of the instance, so every fixed `d ≥ 1` is a special case. For `d = 1` the
problem is bin covering (fill as many bins of size `1` as possible to level at least `1`), which
Assmann, Johnson, Kleitman and Leung (1984) proved NP-hard (as recorded by Csirik, Frenk, Labbé
and Zhang, 1999): an instance of 3-PARTITION with `3m` sizes summing to `mB` has a solution iff
the sizes divided by `B` admit `m` unit covers. Membership in NP: the partition is a
certificate.

Crescenzi and Kann write "Set `X` of vectors"; this module states the list (multiset) variant,
in which equal vectors may repeat. Its case `d = 1` is exactly bin covering as Csirik, Frenk,
Labbé and Zhang define it ("a list `L = (a₁, a₂, …, aₙ)` of items with size `s(aᵢ)`", normalized
to bin capacity `1`), the problem that Assmann et al. proved NP-hard.

A partition into `m` subsets is a map `f` from positions to `Fin m`, the subset `Sⱼ` being the
preimage of `j`. Empty preimages are not unit covers (`d ≥ 1`), so allowing them does not change
the count. A vector is a list of `d` components; a component is a pair
`(numerator, denominator)` with a positive denominator and the numerator at most the
denominator. Numbers use the binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **D-VECTOR COVERING (list of vectors) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted dVectorCovering_mem_NP :
    dVectorCoveringDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to D-VECTOR COVERING (list of vectors).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM D-VECTOR COVERING; Assmann,
Johnson, Kleitman and Leung (1984). -/
public theorem_wanted satDec_polyManyOneRed_dVectorCovering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dVectorCoveringDec

end MetaMathlibExt.Complexity.NPComplete.DVectorCovering
