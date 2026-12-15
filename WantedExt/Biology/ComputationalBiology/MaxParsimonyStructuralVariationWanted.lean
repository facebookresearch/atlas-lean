/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation

/-!
# Hardness of maximum parsimony structural variation with conflict resolution

A complexity result of Hormozdiari et al. for the MPSV-CR problem of
`Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation`.

* `mpsvcrDec_npHard`: for haploid and diploid genomes and all positive rational weights $k$ and
  $l$, the threshold decision version (`mpsvcrDec`: is there a satisfiable set of clusters of
  cost at most a given rational threshold?) is NP-hard (`Cslib.Complexity.NPHard`). Membership in
  NP is not claimed. The answer-preserving map from set cover on the level of instances is proved
  in the model module (`exists_cover_iff`); the NP-hardness of set cover and the
  polynomial-time computability of the map on bitstrings are not.

Their inapproximability result for a haploid genome (Theorem 4.1), `haploid_not_approximable`, is
proved in `Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationInapproximability`.

Instances are finite data `RawInstance` (alignments of the reads, alignments of the clusters
and conflicting pairs of clusters) under the repository's canonical
`MetaMathlibExt.BitstringEncoding`; an algorithm returns a list of cluster indices, read as a set
of clusters by `RawInstance.solutionOf`.

## References

* F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler and
  S. C. Sahinalp, *Next-generation VariationHunter: combinatorial algorithms for transposon
  insertion discovery*, Bioinformatics 26 (2010), i350–i357,
  <https://doi.org/10.1093/bioinformatics/btq216>, PMCID PMC2881400: Section 4.2.1 and
  Theorem 4.1, with the proofs in Supplementary Material, Section 2.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted

open Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation MetaMathlibExt

/-- **NP-hardness of MPSV-CR for all positive weights.** For a haploid ($p = 1$) or diploid
($p = 2$) genome and positive rational weights $k$ and $l$, the MPSV-CR problem takes discordant
paired-end reads with candidate alignments, candidate SV clusters of alignments and a conflict
graph on the clusters, and asks for a set $\mathrm{SC}$ of clusters with no $p + 1$ pairwise
conflicting clusters minimizing
$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe} \delta(\mathrm{SC}, pe)$, where
$\delta(\mathrm{SC}, pe) = 1$ when no cluster of $\mathrm{SC}$ contains an alignment of $pe$
and $0$ otherwise. Its threshold decision version over the canonical bitstring encoding
(`mpsvcrDec p k l`: is there such a set with $g(\mathrm{SC}) \le a / b$ for a given threshold
$(a, b)$?) is NP-hard: every decision problem in NP has a polynomial-time many-one reduction to
it.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1; the proof,
a reduction from minimum set cover, is in Supplementary Material, Section 2. -/
public theorem_wanted mpsvcrDec_npHard (p : ℕ) (hp : p = 1 ∨ p = 2) (k l : ℚ) (hk : 0 < k)
    (hl : 0 < l) : Cslib.Complexity.NPHard (mpsvcrDec p k l)

end WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted
