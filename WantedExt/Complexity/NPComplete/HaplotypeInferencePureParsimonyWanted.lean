/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# HAPLOTYPE INFERENCE BY PURE PARSIMONY is NP-complete

Source:
G. Lancia, M. C. Pinotti, and R. Rizzi, "Haplotyping populations by pure parsimony: complexity
of exact and approximation algorithms", INFORMS Journal on Computing 16 (2004), 348-359,
doi:10.1287/ijoc.1040.0085;
R. Sharan, B. V. Halldórsson, and S. Istrail, "Islands of tractability for parsimony
haplotyping", IEEE/ACM Transactions on Computational Biology and Bioinformatics 3 (2006),
303-311, doi:10.1109/TCBB.2006.40 (NP-hardness, crediting the first proof to E. Hubbell,
unpublished).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HaplotypeInferencePureParsimonyDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony

/-!
# HAPLOTYPE INFERENCE BY PURE PARSIMONY is NP-complete

INSTANCE: a set `G` of genotypes, each a vector of length `m` with entries in `{0, 1, 2}`, and an
integer `K`. QUESTION: is there a set `H` of at most `K` haplotypes (vectors of length `m` with
entries in `{0, 1}`) such that every genotype `g ∈ G` is explained by two haplotypes
`h₁, h₂ ∈ H`, i.e., for each position `k`, `g[k] ∈ {0, 1}` implies `h₁[k] = h₂[k] = g[k]`, and
`g[k] = 2` implies `h₁[k] ≠ h₂[k]`?

The two haplotypes explaining a genotype need not be distinct: a genotype without entries `2`
is explained by one haplotype taken twice. Haplotypes are functions `Fin m → Bool` (`false`
for `0`, `true` for `1`) and `H` is a `Finset` of them, so `|H|` counts distinct haplotypes.
Genotypes are lists of natural numbers, so the alphabet `{0, 1, 2}` and the common length `m`
go in `WellFormed`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `haplotypeInferencePureParsimonyDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `haplotypeInferencePureParsimonyDec` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- **HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted haplotypeInferencePureParsimony_mem_NP :
    haplotypeInferencePureParsimonyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to HAPLOTYPE INFERENCE BY PURE PARSIMONY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lancia, Pinotti, and Rizzi (2004); Sharan, Halldórsson, and
Istrail (2006). -/
public theorem_wanted satDec_polyManyOneRed_haplotypeInferencePureParsimony :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec haplotypeInferencePureParsimonyDec

end MetaMathlibExt.Complexity.NPComplete.HaplotypeInferencePureParsimony
