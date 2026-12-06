/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

/-!
# Partitioned D-statistics for five taxa

The assumed species tree is `(((P₁, P₂), (P₃₁, P₃₂)), O)`, with no gene exchange
between `P₃₁` and `P₃₂`. Site coordinates are `(P₁, P₂, P₃₁, P₃₂, O)`;
`false` is the ancestral allele A and `true` the derived allele B.

This module specifies the three statistics as data. Under the no-gene-flow
multispecies coalescent, symmetry in `P₁` and `P₂` gives zero expected numerators.
Gene flow involving `P₂` and `P₃₁` alone is interpreted through positive `D₁`
and `D₂` near zero. The four-taxon comparison also counts alleles shared by both
`P₃` lineages, whereas these statistics separate the three partitions.

Under the source's unidirectional gene-flow heuristic, significant `D₁₂` supports
`P₃ → P₂`; significant `D₁` with non-significant `D₁₂` supports `P₂ → P₃₁`.
These probabilistic and interpretive claims are context for the definition,
not conclusions of the wanted declaration.
-/

@[expose] public section

namespace WantedExt.Biology.PartitionedDStatisticWanted

/-- The number of sites i in a finite set s whose allele states x_i at the five taxa
(P₁, P₂, P₃₁, P₃₂, O), with false the ancestral allele A and true the derived allele B, equal a
given pattern. -/
def sitePatternCount {ι : Type*} (s : Finset ι) (x : ι → Fin 5 → Bool)
    (pattern : Fin 5 → Bool) : ℕ :=
  (s.filter fun i => x i = pattern).card

/-- **Partitioned D-statistics** (Eaton and Ree 2013). For finitely many biallelic
sites ordered `(P₁, P₂, P₃₁, P₃₂, O)`, with ancestral outgroup (`hO`), return
`(D₁, D₂, D₁₂)` as coordinates `0, 1, 2`. Their ABBA-minus-BABA ratios respectively
use derived alleles present only in `P₃₁`, only in `P₃₂`, and in both lineages.
The hypotheses `h1`, `h2`, `h12` restrict each ratio to its statistical domain:
its pair has a positive total count. Counts are cast to reals before subtraction.
The species-tree and gene-flow assumptions govern interpretation, not computation.

Source: D. A. R. Eaton and R. H. Ree, "Inferring phylogeny and introgression using
RADseq data: an example from flowering plants (Pedicularis: Orobanchaceae)",
Systematic Biology 62 (2013), 689–706, Materials and Methods, "Partitioned
D-statistic test", and Figure 3, https://doi.org/10.1093/sysbio/syt032.
For the four-taxon convention: Durand, Patterson, Reich and Slatkin (2011),
https://doi.org/10.1093/molbev/msr048. -/
def_wanted partitionedD {ι : Type*} (s : Finset ι) (x : ι → Fin 5 → Bool)
    (hO : ∀ i ∈ s, x i 4 = false)
    (h1 : 0 < sitePatternCount s x ![false, true, true, false, false] +
      sitePatternCount s x ![true, false, true, false, false])
    (h2 : 0 < sitePatternCount s x ![false, true, false, true, false] +
      sitePatternCount s x ![true, false, false, true, false])
    (h12 : 0 < sitePatternCount s x ![false, true, true, true, false] +
      sitePatternCount s x ![true, false, true, true, false]) :
    let n := fun pattern => (sitePatternCount s x pattern : ℝ)
    {D : Fin 3 → ℝ //
      D 0 = (n ![false, true, true, false, false] - n ![true, false, true, false, false]) /
        (n ![false, true, true, false, false] + n ![true, false, true, false, false]) ∧
      D 1 = (n ![false, true, false, true, false] - n ![true, false, false, true, false]) /
        (n ![false, true, false, true, false] + n ![true, false, false, true, false]) ∧
      D 2 = (n ![false, true, true, true, false] - n ![true, false, true, true, false]) /
        (n ![false, true, true, true, false] + n ![true, false, true, true, false])}

end WantedExt.Biology.PartitionedDStatisticWanted
