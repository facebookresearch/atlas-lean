/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ChromosomalMovingAverage

/-! # Moving-average chromosomal expression profile -/

@[expose] public section

namespace WantedExt.Biology.ChromosomalExpressionProfileWanted

open Finset Domains.Biology.Omics.ChromosomalMovingAverage

/-- The chromosomal expression profile is the mean of exactly `w` consecutive gene z-scores,
minus the mean of those window means over all valid gene positions of the cell.
`normalize` processes query expression and normal-tissue reference observations on the same
scale, for example log₂(TPM + 1). The reference panel is finite and nonempty. Reference means
and variances use the population divisor; `zScore` subtracts the gene's reference mean and
divides by its reference standard deviation. `GenomicOrder` enumerates precisely the genes
with positive reference variance, excluding zero standard deviation, on their annotated
chromosomes by nondecreasing start coordinate; tied starts are permitted.

Ranks begin at zero within each chromosome. For positive `w`, `windowIndex` covers ranks
`t - h` through `t - h + w - 1`, where `h = (w - 1) / 2`. `ProfilePosition` selects only complete
windows inside one chromosome. Odd widths have equal left and right radii; even widths have
one extra gene after the reported position. Width 150 has 74 genes before and 75 after it.
Recentering weights every valid gene position equally across all finitely many chromosomes.
These choices specify the variance divisor, endpoint handling and even-width orientation.

Sustained positive or negative runs are interpreted as candidate gains or losses. Comparing
with exome-derived copy number by correlation after fixed-width genomic binning (for example
10 Mb) is a downstream validation procedure, rather than a condition defining this profile
or a guarantee that its candidates are true copy-number alterations.

Source: Chung W, Eum HH, Lee HO, et al., "Single-cell RNA-seq enables comprehensive tumour
and immune cell profiling in primary breast cancer", Nature Communications 8:15081 (2017),
Methods, "Copy number inference from RNA-seq data", https://doi.org/10.1038/ncomms15081. -/
public theorem_wanted chromosomalExpressionProfile_eq_recentered_sum
    {I R G C E : Type*} [Fintype R] [Nonempty R] [Fintype C]
    (normalize : E → ℝ) (reference : G → R → E) (expression : I → G → E)
    (length : C → ℕ)
    (genome : GenomicOrder (fun g r ↦ normalize (reference g r)) length)
    (w : ℕ) (i : I) (p : ProfilePosition length w) :
    let ref := fun g r ↦ normalize (reference g r)
    let y := fun g ↦ normalize (expression i g)
    let a : ProfilePosition length w → ℝ := fun q ↦
      (∑ j : Fin w, zScore ref y
        (genome.order ⟨q.1, windowIndex q.2.property j⟩)) / (w : ℝ)
    chromosomalExpressionProfile ref y genome p =
      a p - (∑ q : ProfilePosition length w, a q) /
        (Fintype.card (ProfilePosition length w) : ℝ)

end WantedExt.Biology.ChromosomalExpressionProfileWanted
