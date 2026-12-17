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
public import Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hardness of maximum parsimony structural variation with conflict resolution

Two complexity results of Hormozdiari et al. for the MPSV-CR problem of
`Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariation`.

* `mpsvcrDec_npHard`, proved in
  `Domains.Biology.ComputationalBiology.MaxParsimonyStructuralVariationMpsvcrDecNpHard`: for
  haploid and diploid genomes and all positive rational weights $k$ and $l$, the threshold
  decision version (`mpsvcrDec`: is there a satisfiable set of clusters of cost at most a given
  rational threshold?) is NP-hard (`Cslib.Complexity.NPHard`). Membership in NP is not claimed.
* `haploid_not_approximable`: for a haploid genome and $k = l = 1$, unless $\mathrm{P} =
  \mathrm{NP}$, no polynomial-time algorithm returns, on every instance with $n \ge 1$ clusters,
  a satisfiable set of clusters of cost at most $n^{1 - \varepsilon}$ times the optimum, for any
  constant $\varepsilon > 0$ (Theorem 4.1). The approximation-preserving map from minimum
  independent dominating set on the level of instances is proved in the model module
  (`exists_isIndepDominating_card_le_mul`); the inapproximability of minimum independent
  dominating set and the polynomial-time computability of the map are not.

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

/-- **Haploid MPSV-CR is hard to approximate within $n^{1 - \varepsilon}$** (Theorem 4.1).
Suppose $\mathrm{P} \ne \mathrm{NP}$ and let $\varepsilon > 0$. Then there is no
polynomial-time computable map $A$ from finite data $x$ of MPSV-CR instances to lists of
natural numbers such that, for every $x$ with $n \ge 1$ clusters, the set of clusters named by
$A(x)$ is satisfiable for a haploid genome with the conflict graph of $x$ and its cost
$g = |\mathrm{SC}| + \sum_{pe} \delta(\mathrm{SC}, pe)$ (weights $k = l = 1$) is at most
$n^{1 - \varepsilon}$ times the cost of every satisfiable set of clusters.

Source: F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan,
E. E. Eichler and S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms
for transposon insertion discovery", Bioinformatics 26 (2010), i350–i357, Section 4.2.1 and Theorem
4.1; the proof, an approximation-preserving reduction from minimum independent dominating set, is in
Supplementary Material, Section 2. -/
public theorem_wanted haploid_not_approximable :
    ComplexityTheory.P ≠ ComplexityTheory.NP → ∀ ε : ℝ, 0 < ε →
      ¬ ∃ A : RawInstance → List ℕ, ComplexityTheory.IsPolyTime A ∧
        ∀ x : RawInstance, 1 ≤ x.2.1.length →
          x.toInstance.IsSatisfiable 1 x.conflictGraph (x.solutionOf (A x)) ∧
            ∀ SC, x.toInstance.IsSatisfiable 1 x.conflictGraph SC →
              x.toInstance.cost 1 1 (x.solutionOf (A x)) ≤
                (x.2.1.length : ℝ) ^ (1 - ε) * x.toInstance.cost 1 1 SC

end WantedExt.Biology.ComputationalBiology.MaxParsimonyStructuralVariationWanted
