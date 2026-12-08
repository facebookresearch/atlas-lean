/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is NP-complete

Source:
R. Cilibrasi, L. van Iersel, S. Kelk and J. Tromp, "The complexity of the single individual
SNP haplotyping problem", Algorithmica 49 (2007), 13-36, doi:10.1007/s00453-007-0029-z,
arXiv:q-bio/0508012, Section II.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

/-!
# MINIMUM ERROR CORRECTION (single individual SNP haplotyping) is NP-complete

An SNP matrix is an `n × m` matrix with entries in `{0, 1, -}`, where `-` is a hole. For a
row `X ∈ {0, 1, -}^m` and a haplotype `Y ∈ {0, 1}^m`, `d(X, Y)` is the number of positions
where `X` is `0` and `Y` is `1`, or vice versa; holes do not count. A matrix is feasible iff
there are two haplotypes `H₁, H₂ ∈ {0, 1}^m` such that every row `r` has `d(r, H₁) = 0` or
`d(r, H₂) = 0`. A flip converts a `0` entry to `1` or vice versa (holes are never flipped).
MEC asks for the smallest number of flips that makes the matrix feasible; its decision form:
given the matrix and an integer `K`, can at most `K` flips make it feasible? Cilibrasi, van
Iersel, Kelk and Tromp (2007) proved MEC NP-hard already for gapless matrices (Lemma 1,
Ungapped-MEC, "and hence 1-gap MEC and also the general MEC").

At most `K` flips make the matrix feasible iff there are haplotypes `H₁, H₂` and an assignment
of each row `r` to one of them with `∑_r d(r, H_{side r}) ≤ K`: flipping the `d(r, H_{side r})`
mismatched entries of each row makes it agree with its haplotype; conversely, if flips make
every row `r` agree with `H_{side r}` off the holes, they flip at least the
`d(r, H_{side r})` mismatched entries of `r`. `MinimumErrorCorrectionFeasible` states the
question in this form.

Entries are `0`, `1`, and `2` for a hole.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **MINIMUM ERROR CORRECTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted minimumErrorCorrection_mem_NP :
    minimumErrorCorrectionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MINIMUM ERROR CORRECTION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Cilibrasi, van Iersel, Kelk and Tromp (2007), Section II.
-/
public theorem_wanted satDec_polyManyOneRed_minimumErrorCorrection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumErrorCorrectionDec

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
