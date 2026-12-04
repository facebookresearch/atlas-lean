/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PERFECT PHYLOGENY MIXTURE DECONVOLUTION with two states and two samples is NP-complete

Source:
M. El-Kebir, G. Satas, L. Oesper and B. J. Raphael, "Multi-state perfect phylogeny mixture
deconvolution and applications to cancer sequencing", arXiv:1604.02605 (2016), Theorem 3
(proof in Supplementary Section A.4, by reduction from SUBSET SUM).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
public import Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

/-!
# PERFECT PHYLOGENY MIXTURE DECONVOLUTION with two states and two samples is NP-complete

INSTANCE: a frequency tensor with `k = 2` states and `m = 2` samples on `n` characters, given by
the rational frequencies `f_{p,(c,1)} ∈ [0, 1]` of state `1` (state `0` has frequency
`1 - f_{p,(c,1)}`).
QUESTION: is there an `n,2`-complete perfect phylogeny tree `T` and a usage matrix `U`
(nonnegative, rows summing to `1`) with `F = U B`, `B` the binary matrix of `T`?

The language is
`Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution.twoStateTwoSampleDec`,
which decodes the instance from a bitstring with the canonical
`MetaMathlibExt.BitstringEncoding`; undecodable bitstrings and malformed instances are
no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`:
membership in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SUBSET SUM (`Cslib.Complexity.Karp.subsetSumDec`), the
problem the source reduces from.
-/

open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution

/-- **Two-state, two-sample PPMDP belongs to NP.** The language `twoStateTwoSampleDec` of
well-formed instances (two samples, two states) whose frequency tensor some complete perfect
phylogeny tree generates is in `Cslib.Complexity.NP`: a yes-instance has a certificate of
polynomially bounded length checkable in polynomial time.

Source: arXiv:1604.02605, Theorem 3 (membership: Supplementary Section A.4). -/
public theorem_wanted twoStateTwoSampleDec_mem_NP :
    twoStateTwoSampleDec ∈ Cslib.Complexity.NP

/-- **SUBSET SUM reduces to two-state, two-sample PPMDP.** There is a polynomial-time many-one
reduction from SUBSET SUM (`Cslib.Complexity.Karp.subsetSumDec`: some sublist of the listed
natural numbers sums to the target) to `twoStateTwoSampleDec`, preserving the answer on every
bitstring, malformed encodings included.

Source: arXiv:1604.02605, Theorem 3 (hardness by reduction from SUBSET SUM: Supplementary
Section A.4). -/
public theorem_wanted subsetSumDec_polyManyOneRed_twoStateTwoSampleDec :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.subsetSumDec twoStateTwoSampleDec

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution
