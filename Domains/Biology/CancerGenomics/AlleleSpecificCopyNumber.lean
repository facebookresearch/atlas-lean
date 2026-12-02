/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allele-specific copy number from logR and BAF

A tumour sample of purity `ρ` mixes cancer cells of ploidy `ψ` with diploid normal cells. At a
site where the normal cells are heterozygous, let the cancer cells carry `n₁` copies of allele 1
and `n₂` copies of allele 2. In the noise-free model the coverage relative to the sample
average, `2 ^ logR`, is the copy ratio of the total copy number `n₁ + n₂` (Carter et al. 2012,
Eq. 1), and the fraction of reads from allele 1, the B-allele frequency `BAF`, is the allelic
fraction of a heterozygous germline variant present in `n₁` copies per cancer cell at that copy
number (Carter et al. 2012, Eq. 11):

* `2 ^ logR = copyRatio ρ ψ (n₁ + n₂) = (ρ * (n₁ + n₂) + 2 * (1 - ρ)) / (ρ * ψ + 2 * (1 - ρ))`;
* `BAF = germlineAF ρ (n₁ + n₂) n₁ = (ρ * n₁ + (1 - ρ)) / (ρ * (n₁ + n₂) + 2 * (1 - ρ))`.

These are Eqs. 1 and 2 of ASCAT (Van Loo et al. 2010) with `γ = 1`, allele 1 as their B allele
and `ψ` as their tumour ploidy `ψ_t`.

LOHHLA (McGranahan et al. 2017, STAR Methods, Step 5) inverts these relations to estimate the
copy numbers of the two homologous HLA alleles. With `D = 2 * (1 - ρ) + ρ * ψ`, multiplying them
gives `BAF * 2 ^ logR * D = ρ * n₁ + (1 - ρ)` and `(1 - BAF) * 2 ^ logR * D = ρ * n₂ + (1 - ρ)`,
which are linear in the copy numbers, so that `n₁ = (ρ - 1 + BAF * 2 ^ logR * D) / ρ` and
`n₂ = (ρ - 1 - (BAF - 1) * 2 ^ logR * D) / ρ`. In the archived full text of McGranahan et al.
(PMC5720478) the second of these equations reads
`n₂ = (ρ - 1 - 2 * (BAF - 1) ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ`, with the exponent `logR` on
`BAF - 1`. Inverting Eqs. 1 and 2 of Van Loo et al. (2010) gives `(BAF - 1) * 2 ^ logR` there,
as it gives the `BAF * 2 ^ logR` of the source's equation for allele 1.

## Main results

* `alleleCopyNumber_of_logR_baf`: for `0 < ρ ≤ 1` and `0 < ψ`, the total copy number
  `ρ * (n₁ + n₂) + 2 * (1 - ρ)` is positive exactly when `ρ < 1` or `(n₁, n₂) ≠ (0, 0)`; on the
  pairs of natural numbers where it is positive, `(n₁, n₂) ↦ (logR, BAF)` is injective, and
  `n₁ = (ρ - 1 + BAF * 2 ^ logR * D) / ρ`, `n₂ = (ρ - 1 - (BAF - 1) * 2 ^ logR * D) / ρ` (as
  inverting Van Loo et al. 2010, Eqs. 1 and 2, gives it) and
  `n₁ + n₂ = (2 ^ logR * D - 2 * (1 - ρ)) / ρ`.

## References

* N. McGranahan et al., *Allele-specific HLA loss and immune escape in lung cancer evolution*,
  Cell 171 (2017), 1259–1271, STAR Methods, LOHHLA algorithm, Steps 4–5.
  <https://doi.org/10.1016/j.cell.2017.10.001>
* P. Van Loo et al., *Allele-specific copy number analysis of tumors*, Proc. Natl. Acad. Sci.
  USA 107 (2010), 16910–16915, Eqs. 1 and 2 (ASCAT). <https://doi.org/10.1073/pnas.1009843107>
* S. L. Carter et al., *Absolute quantification of somatic DNA alterations in human cancer*,
  Nat. Biotechnol. 30 (2012), 413–421 (Eqs. 1, 11).
-/

public section

namespace Domains.Biology.CancerGenomics.AlleleSpecificCopyNumber

open MathlibExt.Biology.CancerGenomics.Absolute

/- The recovery formulas, for real copy numbers: `2 ^ logR * (2 * (1 - ρ) + ρ * ψ)` is the total
copy number `ρ * (x₁ + x₂) + 2 * (1 - ρ)`, and `BAF` times it is `ρ * x₁ + (1 - ρ)`. -/
private theorem copyNumber_eq_of_logR_baf {ρ ψ x₁ x₂ logR baf : ℝ} (hρ0 : 0 < ρ)
    (hD : 0 < mixCopy ρ ψ) (hT : 0 < mixCopy ρ (x₁ + x₂))
    (hR : (2 : ℝ) ^ logR = copyRatio ρ ψ (x₁ + x₂)) (hB : baf = germlineAF ρ (x₁ + x₂) x₁) :
    x₁ = (ρ - 1 + baf * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      x₂ = (ρ - 1 - (baf - 1) * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      x₁ + x₂ = (2 ^ logR * (2 * (1 - ρ) + ρ * ψ) - 2 * (1 - ρ)) / ρ := by
  have hX : (2 : ℝ) ^ logR * (2 * (1 - ρ) + ρ * ψ) = mixCopy ρ (x₁ + x₂) := by
    rw [hR, copyRatio, show 2 * (1 - ρ) + ρ * ψ = mixCopy ρ ψ by unfold mixCopy; ring,
      div_mul_cancel₀ _ hD.ne']
  have hY : baf * mixCopy ρ (x₁ + x₂) = (1 - ρ) + ρ * x₁ := by
    rw [hB, germlineAF, div_mul_cancel₀ _ hT.ne']
  have hT' : mixCopy ρ (x₁ + x₂) = ρ * (x₁ + x₂) + 2 * (1 - ρ) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff hρ0.ne']
  · linear_combination -(baf * hX) - hY
  · linear_combination (baf - 1) * hX + hY - hT'
  · linear_combination -hX - hT'

/-- **Allele-specific copy number from logR and BAF under purity and ploidy** (McGranahan et al.
2017, STAR Methods, LOHHLA Steps 4–5). Let the purity be `0 < ρ ≤ 1` and the cancer-cell ploidy
`0 < ψ`, and let the cancer cells carry `n₁` copies of allele 1 and `n₂` copies of allele 2,
natural numbers, at a site where the diploid normal cells are heterozygous. Then:

* the total copy number `mixCopy ρ (n₁ + n₂) = ρ * (n₁ + n₂) + 2 * (1 - ρ)` is positive exactly
  when `ρ < 1` or `n₁` and `n₂` are not both `0`;
* on the pairs `(n₁, n₂)` where it is positive, the map `(n₁, n₂) ↦ (logR, BAF)`, that is
  `(n₁, n₂) ↦ (Real.logb 2 (copyRatio ρ ψ (n₁ + n₂)), germlineAF ρ (n₁ + n₂) n₁)`, is injective,
  where `copyRatio ρ ψ (n₁ + n₂) = (ρ * (n₁ + n₂) + 2 * (1 - ρ)) / (ρ * ψ + 2 * (1 - ρ))` and
  `germlineAF ρ (n₁ + n₂) n₁ = ((1 - ρ) + ρ * n₁) / (ρ * (n₁ + n₂) + 2 * (1 - ρ))`;
* for such a pair, all real `logR` and `BAF` with `2 ^ logR = copyRatio ρ ψ (n₁ + n₂)` and
  `BAF = germlineAF ρ (n₁ + n₂) n₁` satisfy
  `n₁ = (ρ - 1 + BAF * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ`,
  `n₂ = (ρ - 1 - (BAF - 1) * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ` and
  `n₁ + n₂ = (2 ^ logR * (2 * (1 - ρ) + ρ * ψ) - 2 * (1 - ρ)) / ρ`.

The two model equations are Eqs. 1 and 2 of ASCAT (P. Van Loo et al., *Allele-specific copy
number analysis of tumors*, Proc. Natl. Acad. Sci. USA 107 (2010), 16910–16915,
<https://doi.org/10.1073/pnas.1009843107>) with `γ = 1`, allele 1 as their B allele and `ψ` as
their tumour ploidy `ψ_t`, and the formula for `n₂` is what inverting them gives; the archived
full text of McGranahan et al. prints that formula with the exponent `logR` on `BAF - 1`. -/
theorem alleleCopyNumber_of_logR_baf {ρ ψ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 0 < ψ) :
    (∀ n₁ n₂ : ℕ, 0 < mixCopy ρ (n₁ + n₂) ↔ ρ < 1 ∨ ¬(n₁ = 0 ∧ n₂ = 0)) ∧
    Set.InjOn
      (fun n : ℕ × ℕ =>
        (Real.logb 2 (copyRatio ρ ψ (n.1 + n.2)), germlineAF ρ (n.1 + n.2) n.1))
      {n | 0 < mixCopy ρ (n.1 + n.2)} ∧
    ∀ (n₁ n₂ : ℕ) (logR baf : ℝ), 0 < mixCopy ρ (n₁ + n₂) →
      (2 : ℝ) ^ logR = copyRatio ρ ψ (n₁ + n₂) → baf = germlineAF ρ (n₁ + n₂) n₁ →
      (n₁ : ℝ) = (ρ - 1 + baf * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      (n₂ : ℝ) = (ρ - 1 - (baf - 1) * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      (n₁ : ℝ) + n₂ = (2 ^ logR * (2 * (1 - ρ) + ρ * ψ) - 2 * (1 - ρ)) / ρ := by
  have hD : 0 < mixCopy ρ ψ := mixCopy_pos hρ0.le hρ1 hψ
  refine ⟨fun n₁ n₂ => ?_, ?_, fun n₁ n₂ logR baf hT hR hB =>
    copyNumber_eq_of_logR_baf hρ0 hD hT hR hB⟩
  · -- The total copy number is positive exactly off the case `ρ = 1`, `n₁ = n₂ = 0`.
    have hn : (0 : ℝ) ≤ n₁ + n₂ := by positivity
    unfold mixCopy
    constructor
    · intro h
      rcases hρ1.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ?_
        rintro ⟨rfl, rfl⟩
        rw [heq] at h
        norm_num at h
    · rintro (hlt | hne)
      · nlinarith [mul_nonneg hρ0.le hn]
      · have h1 : (1 : ℝ) ≤ n₁ + n₂ := by
          have : 1 ≤ n₁ + n₂ := by omega
          exact_mod_cast this
        nlinarith
  · -- Injectivity: the formulas recover `n₁` and `n₂` from `(logR, BAF)`.
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb h
    simp only [Set.mem_ofPred_eq] at ha hb
    simp only [Prod.mk.injEq] at h
    obtain ⟨hlog, hbaf⟩ := h
    have hpow : ∀ m₁ m₂ : ℕ, 0 < mixCopy ρ (m₁ + m₂) →
        (2 : ℝ) ^ Real.logb 2 (copyRatio ρ ψ (m₁ + m₂)) = copyRatio ρ ψ (m₁ + m₂) :=
      fun m₁ m₂ hm => Real.rpow_logb two_pos (by norm_num) (div_pos hm hD)
    obtain ⟨ea₁, ea₂, -⟩ := copyNumber_eq_of_logR_baf hρ0 hD ha (hpow a₁ a₂ ha) rfl
    obtain ⟨eb₁, eb₂, -⟩ := copyNumber_eq_of_logR_baf
      (logR := Real.logb 2 (copyRatio ρ ψ (a₁ + a₂))) hρ0 hD hb
      (by rw [hlog]; exact hpow b₁ b₂ hb) hbaf
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast ea₁.trans eb₁.symm, by exact_mod_cast ea₂.trans eb₂.symm⟩

end Domains.Biology.CancerGenomics.AlleleSpecificCopyNumber
