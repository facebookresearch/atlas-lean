/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LINEAR COMPLEMENTARITY is NP-complete

Source:
S. J. Chung, "NP-completeness of the linear complementarity problem", Journal of Optimization
Theory and Applications 60 (1989), 393-399, doi:10.1007/BF00940344.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LinearComplementarityDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

/-!
# LINEAR COMPLEMENTARITY is NP-complete

INSTANCE: an `n × n` integer matrix `M` and an integer vector `q` of length `n`.
QUESTION: are there vectors `w, z` with `w - M z = q`, `w ≥ 0`, `z ≥ 0` and `wᵀ z = 0`?

Chung (1989) proved that deciding whether a linear complementarity problem `LCP(q, M)` has a
solution is NP-complete. Since `w = M z + q` is determined by `z`, the question asks for a
rational `z ≥ 0` with `M z + q ≥ 0` and `zᵀ (M z + q) = 0`. Solutions are sought over `ℚ`; with
integer data this loses nothing: a solution fixes, for each index, which of `zⱼ` and `wⱼ` is zero,
and the remaining linear feasibility system with integer coefficients has a rational solution
whenever it has a real one.

Numbers use the canonical binary encoding; an integer `a` is a pair `(p, n)` of naturals with
`a = p - n`, as in `ZeroOneILPWanted`. The matrix is given as `n` rows of `n` entries each.

Membership in NP: the certificate is the complementary support (which of `zⱼ`, `wⱼ` may be
nonzero for each `j`), and the remaining linear system is solved in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **LINEAR COMPLEMENTARITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted linearComplementarity_mem_NP :
    linearComplementarityDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LINEAR COMPLEMENTARITY.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Chung (1989). -/
public theorem_wanted satDec_polyManyOneRed_linearComplementarity :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec linearComplementarityDec

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity
