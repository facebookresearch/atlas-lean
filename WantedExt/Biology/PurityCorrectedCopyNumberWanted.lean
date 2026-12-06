/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.Absolute

@[expose] public section

namespace WantedExt.Biology.PurityCorrectedCopyNumberWanted

open MathlibExt.Biology.CancerGenomics.Absolute

/-- **Purity-corrected integer copy number.** For purity `0 < α ≤ 1`, malignant-cell ploidy
`0 < τ`, natural-number locus copies `q`, and diploid normal cells, put `D = mixCopy α τ`
and `R x = copyRatio α τ (q x)`. The observation map is affine and injective, and inversion
recovers every copy number exactly. The correction `C r = (D * r - 2 * (1 - α)) / (α * τ)`
gives the pure-tumour ratio `q x / τ`. It is affine and strictly increasing on all real inputs,
with slope `D / (α * τ) = 1 + 2 * (1 - α) / (α * τ) ≥ 1`. Contamination contracts deviations
from one by the factor `α * τ / D ∈ (0, 1]`; correction applies the inverse dilation.
For finite nonnegative weights summing to one, with `τ` their weighted mean copy number,
the observed ratios have weighted mean one. If `τ = 2` or `α = 1`, then `D = τ`, the correction
simplifies to `r / α - 2 * (1 - α) / (α * τ)`, and the contraction factor is `α`.

Sources: S. L. Carter et al., "Absolute quantification of somatic DNA alterations in human
cancer", Nature Biotechnology 30 (2012), 413–421, Eq. 1, https://doi.org/10.1038/nbt.2203;
T. I. Zack et al., "Pan-cancer patterns of somatic copy number alteration", Nature Genetics
45 (2013), 1134–1140, Methods §5, https://doi.org/10.1038/ng.2760. The simplified correction
printed by Zack et al. is restricted here to the diploid-tumour or pure-tumour cases. -/
public theorem_wanted purity_corrected_copy_number {ι : Type*} (q : ι → ℕ) {α τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    let D := mixCopy α τ
    let R : ι → ℝ := fun x => copyRatio α τ (q x : ℝ)
    let C : ℝ → ℝ := fun r => (D * r - 2 * (1 - α)) / (α * τ)
    0 < D ∧
      (∀ t : ℝ, copyRatio α τ t = slope α τ * t + intercept α τ) ∧
      Function.Injective (copyRatio α τ) ∧
      (∀ x, (q x : ℝ) = D * R x / α - 2 * (1 - α) / α) ∧
      (∀ x, C (R x) = (q x : ℝ) / τ ∧
        (q x : ℝ) / τ = copyRatio 1 τ (q x : ℝ)) ∧
      (∀ r : ℝ, C r = D / (α * τ) * r - 2 * (1 - α) / (α * τ)) ∧
      StrictMono C ∧
      (D / (α * τ) = 1 + 2 * (1 - α) / (α * τ) ∧ 1 ≤ D / (α * τ)) ∧
      (0 < α * τ / D ∧ α * τ / D ≤ 1) ∧
      (∀ x, R x - 1 = (α * τ / D) * ((q x : ℝ) / τ - 1) ∧
        (q x : ℝ) / τ - 1 = (D / (α * τ)) * (R x - 1)) ∧
      (∀ (s : Finset ι) (w : ι → ℝ), (∀ x ∈ s, 0 ≤ w x) →
        (∑ x ∈ s, w x) = 1 → τ = ∑ x ∈ s, w x * (q x : ℝ) →
        (∑ x ∈ s, w x * R x) = 1) ∧
      ((τ = 2 ∨ α = 1) → D = τ ∧
        (∀ r : ℝ, C r = r / α - 2 * (1 - α) / (α * τ)) ∧ α * τ / D = α)

end WantedExt.Biology.PurityCorrectedCopyNumberWanted
