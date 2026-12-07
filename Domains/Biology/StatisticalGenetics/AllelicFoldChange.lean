/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allelic fold change of a cis-eQTL

Under the additive model of cis-regulation of Mohammadi et al. (2017), a cis-regulatory variant
with a reference and an alternative allele acts only on the copy of the gene on its own
chromosome: a haplotype carrying the reference allele contributes `eRef` to the expression of the
gene and one carrying the alternative allele contributes `eAlt`, whatever the other haplotype
carries, and the expression of a diploid cell is the sum of the contributions of its two
haplotypes. The **allelic fold change** is the logarithm to base `2` of the ratio of the two
contributions, `aFC = log₂ (eAlt / eRef)` (`allelicFoldChange`).

Write `eRef = c` and `eAlt = k * c`, with `c > 0` and `k > 0`. An individual with `g ∈ {0, 1, 2}`
alternative alleles then has expected expression `e(g) = (2 - g) * c + g * k * c`, so that
`e(0) = 2 * c`, `e(1) = (1 + k) * c` and `e(2) = 2 * k * c`. The allelic fold change is
`log₂ k = log₂ (e(2) / e(0))`, and in a heterozygote the ratio `(k * c) / c` of the expression of
the alternative allele to that of the reference allele is `k`.

## Main definitions

* `allelicFoldChange eRef eAlt`: the allelic fold change `log₂ (eAlt / eRef)`.

## Main results

* `allelicFoldChange_spec`: for `c > 0`, `k > 0` and `e g = (2 - g) * c + g * k * c` for `g ≤ 2`,
  `e 0 = 2 * c`, `e 1 = (1 + k) * c`, `e 2 = 2 * k * c`,
  `allelicFoldChange c (k * c) = log₂ k = log₂ (e 2 / e 0)`, `2 ^ allelicFoldChange c (k * c) = k`
  and `(k * c) / c = k`.
* `allelicFoldChange_swap`: exchanging the roles of the two alleles negates the allelic fold
  change, `allelicFoldChange eAlt eRef = -allelicFoldChange eRef eAlt` for all real `eRef` and
  `eAlt`.
* `affine_and_logb_affine_iff`: for `c > 0`, `k > 0` and `e` as above, the expected expression
  `e g = 2 * c + (k - 1) * c * g` is an affine function of `g ∈ {0, 1, 2}`, while `log₂ (e g)` is
  one exactly when `k = 1`.

## Conventions

`allelicFoldChange` is a total function of real `eRef` and `eAlt`, meant for `eRef > 0` and
`eAlt > 0`, where `log₂ (eAlt / eRef)` is the logarithm of a positive ratio. Elsewhere its value is
that of Mathlib's `Real.logb 2` at `eAlt / eRef`, which is `Real.log |eAlt / eRef| / Real.log 2`,
with `Real.log 0 = 0` and `eAlt / 0 = 0`. Each statement says which arguments it needs.

Mohammadi et al. call the logarithm `s₁,₀ = log₂ δ₁,₀` the log allelic fold change, abbreviated
aFC, and also call the ratio `δ₁,₀` itself the aFC; here the allelic fold change is the logarithm.

## References

* P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory effect
  size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017),
  1872–1884, <https://doi.org/10.1101/gr.216747.116>: Results, "Additive model of regulation"
  (Eqs. 1–4), Box 1, Box 4 and Fig. 1; Methods (Eqs. 8, 10–12 and 17).
* The GTEx Consortium, *Genetic effects on gene expression across human tissues*, Nature 550
  (2017), 204–213, <https://doi.org/10.1038/nature24277>, which takes the allelic fold change as
  the effect size of cis-eQTLs and estimates it from total and from allele-specific expression.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AllelicFoldChange

/-- **Allelic fold change.** Let a cis-regulatory variant have a reference and an alternative
allele, and let each haplotype of a diploid cell contribute additively to the expression of the
gene, `eRef` if it carries the reference allele and `eAlt` if it carries the alternative allele.
The allelic fold change is the logarithm to base `2` of the ratio of the two contributions,

`aFC = log₂ (eAlt / eRef)`.

With `eRef = c > 0` and `eAlt = k * c`, `k > 0`, it is `log₂ k`, which is also
`log₂ (e(2) / e(0))` for the expected expression `e(g) = (2 - g) * c + g * k * c` of an individual
with `g` alternative alleles (`allelicFoldChange_spec`). Where `eAlt / eRef ≤ 0`, as when
`eRef = 0` (`eAlt / 0 = 0`), the value is Mathlib's convention for `Real.logb 2`,
`Real.log |eAlt / eRef| / Real.log 2` with `Real.log 0 = 0`.

Source: P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory
effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017),
1872–1884, Results, "Additive model of regulation" (Eqs. 1–4 and the log allelic fold change
`s₁,₀ = log₂ δ₁,₀`), <https://doi.org/10.1101/gr.216747.116>. -/
noncomputable def allelicFoldChange (eRef eAlt : ℝ) : ℝ := Real.logb 2 (eAlt / eRef)

theorem allelicFoldChange_mul (k : ℝ) {c : ℝ} (hc : c ≠ 0) :
    allelicFoldChange c (k * c) = Real.logb 2 k := by
  rw [allelicFoldChange, mul_div_cancel_right₀ k hc]

/-- **Expected expression by genotype and allelic fold change in the additive model.** Let a
haplotype carrying the reference allele of a cis-regulatory variant contribute `c > 0` to the
expression of the gene and one carrying the alternative allele contribute `k * c`, with `k > 0`,
and let `e : ℕ → ℝ` give the expected expression of an individual with `g ≤ 2` alternative
alleles, `e g = (2 - g) * c + g * k * c`. Then:

* `e 0 = 2 * c`, `e 1 = (1 + k) * c` and `e 2 = 2 * k * c`;
* the allelic fold change is `allelicFoldChange c (k * c) = log₂ k = log₂ (e 2 / e 0)`, and
  `2 ^ allelicFoldChange c (k * c) = k`;
* in a heterozygote the ratio of the expression of the alternative allele to that of the reference
  allele is `(k * c) / c = k`, whose logarithm to base `2` is again the allelic fold change.

Source: P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory
effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017),
1872–1884, Results, "Additive model of regulation" (Eqs. 1–4) and Box 1, and Methods (Eqs. 8 and
10), <https://doi.org/10.1101/gr.216747.116>. -/
theorem allelicFoldChange_spec {c k : ℝ} (hc : 0 < c) (hk : 0 < k) {e : ℕ → ℝ}
    (he : ∀ g : ℕ, g ≤ 2 → e g = (2 - (g : ℝ)) * c + g * k * c) :
    e 0 = 2 * c ∧ e 1 = (1 + k) * c ∧ e 2 = 2 * k * c ∧
      allelicFoldChange c (k * c) = Real.logb 2 k ∧
      allelicFoldChange c (k * c) = Real.logb 2 (e 2 / e 0) ∧
      (2 : ℝ) ^ allelicFoldChange c (k * c) = k ∧
      k * c / c = k := by
  have h0 : e 0 = 2 * c := by rw [he 0 (by norm_num)]; push_cast; ring
  have h1 : e 1 = (1 + k) * c := by rw [he 1 (by norm_num)]; push_cast; ring
  have h2 : e 2 = 2 * k * c := by rw [he 2 le_rfl]; push_cast; ring
  have hafc : allelicFoldChange c (k * c) = Real.logb 2 k := allelicFoldChange_mul k hc.ne'
  refine ⟨h0, h1, h2, hafc, ?_, ?_, mul_div_cancel_right₀ k hc.ne'⟩
  · rw [hafc, h0, h2, show 2 * k * c / (2 * c) = k by field_simp]
  · rw [hafc, Real.rpow_logb (by norm_num) (by norm_num) hk]

/-- **Exchanging the two alleles negates the allelic fold change.** For all real `eRef` and
`eAlt`, `allelicFoldChange eAlt eRef = -allelicFoldChange eRef eAlt`: taking the alternative
allele as the reference changes only the sign of the allelic fold change.

Source: P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory
effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017),
1872–1884, Box 4 (`s_{i,j} = -s_{j,i}`), <https://doi.org/10.1101/gr.216747.116>. -/
theorem allelicFoldChange_swap (eRef eAlt : ℝ) :
    allelicFoldChange eAlt eRef = -allelicFoldChange eRef eAlt := by
  rw [allelicFoldChange, allelicFoldChange, ← Real.logb_inv, inv_div]

/-- **Linear and logarithmic scales of the additive model.** Let a
haplotype carrying the reference allele of a cis-regulatory variant contribute `c > 0` to the
expression of the gene and one carrying the alternative allele contribute `k * c`, with `k > 0`,
and let `e : ℕ → ℝ` give the expected expression of an individual with `g ≤ 2` alternative
alleles, `e g = (2 - g) * c + g * k * c`. Then:

* `e g = 2 * c + (k - 1) * c * g` for every `g ≤ 2`, an affine function of the number of
  alternative alleles, with intercept `2 * c` and slope `(k - 1) * c`;
* `log₂ (e g)` is an affine function of `g ∈ {0, 1, 2}`, that is `log₂ (e g) = α + β * g` for
  some real `α` and `β` and every `g ≤ 2`, exactly when `k = 1`.

Source: P. Mohammadi, S. E. Castel, A. A. Brown and T. Lappalainen, *Quantifying the regulatory
effect size of cis-acting genetic variation using allelic fold change*, Genome Research 27 (2017),
1872–1884, Fig. 1 and Methods (Eqs. 10–12 and 17), which observe that expression is linear in the
number of alternative alleles and that log₂-transformed expression is not,
<https://doi.org/10.1101/gr.216747.116>. -/
theorem affine_and_logb_affine_iff {c k : ℝ} (hc : 0 < c) (hk : 0 < k) {e : ℕ → ℝ}
    (he : ∀ g : ℕ, g ≤ 2 → e g = (2 - (g : ℝ)) * c + g * k * c) :
    (∀ g : ℕ, g ≤ 2 → e g = 2 * c + (k - 1) * c * g) ∧
      ((∃ α β : ℝ, ∀ g : ℕ, g ≤ 2 → Real.logb 2 (e g) = α + β * g) ↔ k = 1) := by
  have h0 : e 0 = 2 * c := by rw [he 0 (by norm_num)]; push_cast; ring
  have h1 : e 1 = (1 + k) * c := by rw [he 1 (by norm_num)]; push_cast; ring
  have h2 : e 2 = 2 * k * c := by rw [he 2 le_rfl]; push_cast; ring
  refine ⟨fun g hg => by rw [he g hg]; ring, fun hex => ?_, fun hk1 => ?_⟩
  · -- On the log₂ scale an affine function has `x₀ + x₂ = 2 * x₁`, so `e 0 * e 2 = e 1 ^ 2`.
    obtain ⟨α, β, h⟩ := hex
    have hx0 := h 0 (by norm_num)
    have hx1 := h 1 (by norm_num)
    have hx2 := h 2 le_rfl
    have hpos0 : 0 < e 0 := by rw [h0]; positivity
    have hpos1 : 0 < e 1 := by rw [h1]; positivity
    have hpos2 : 0 < e 2 := by rw [h2]; positivity
    have hlog : Real.logb 2 (e 0 * e 2) = Real.logb 2 (e 1 ^ 2) := by
      rw [Real.logb_mul hpos0.ne' hpos2.ne', Real.logb_pow, hx0, hx1, hx2]
      push_cast
      ring
    have hprod : e 0 * e 2 = e 1 ^ 2 :=
      Real.logb_injOn_pos (by norm_num) (Set.mem_Ioi.2 (mul_pos hpos0 hpos2))
        (Set.mem_Ioi.2 (pow_pos hpos1 2)) hlog
    rw [h0, h1, h2] at hprod
    have hsq : (k - 1) ^ 2 * c ^ 2 = 0 := by linear_combination -hprod
    have hk1 : k - 1 = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hsq).resolve_right (by positivity))
    linarith
  · -- With `k = 1` every genotype has expected expression `2 * c`.
    refine ⟨Real.logb 2 (2 * c), 0, fun g hg => ?_⟩
    rw [he g hg, hk1, zero_mul, add_zero]
    congr 1
    ring

end Domains.Biology.StatisticalGenetics.AllelicFoldChange
