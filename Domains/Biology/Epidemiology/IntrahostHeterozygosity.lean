/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# The normalized intrahost heterozygosity `R_H`

A malaria infection is polygenomic when it carries more than one parasite genotype. Genotyping a
panel of biallelic SNPs calls a site heterozygous when both alleles are present. Wong et al.
(2022) normalize the observed heterozygosity `H_poly` of a polygenomic sample by the
heterozygosity `H_sup` expected of a superinfection of complexity two:
`R_H = 1 - H_poly / H_sup`.

## Main definitions

* `observedHeterozygosity`: heterozygous sites over non-missing sites of one barcode.
* `pairHeterozygosity`: discordant alleles over comparable sites of two monogenomic barcodes.
* `meanPairHeterozygosity`: the estimate of `H_sup` from a family of drawn barcode pairs.
* `rH`: the metric `R_H`.
* `unrelatedHeterozygosity`: the probability of a heterozygous call at one site for `k ≥ 1`
  strains with independent alleles.

## Main results

* `rH_superinfection`: the expected values of `R_H` for superinfections of complexity two, three
  and four in the independent-strain site model.

The regional inverse-variance average of the source is
`∑ i, MathlibExt.Probability.Statistics.MetaAnalysis.inverseVarianceWeights v i * x i`, and
`MathlibExt.Probability.Statistics.MetaAnalysis.sum_inverseVarianceWeights_mul` rewrites it as
`(∑ i, (v i)⁻¹ * x i) / ∑ i, (v i)⁻¹`. The values for cotransmission chains come from the
source's simulations and are not formalized here.

## References

* W. Wong, S. Volkman, R. Daniels et al., "R_H: a genetic metric for measuring intrahost
  Plasmodium falciparum relatedness and distinguishing cotransmission from superinfection",
  PNAS Nexus 1 (2022), pgac187, eqs. (1)–(3) and Figure 4A.
-/

open Filter Topology

namespace Domains.Biology.Epidemiology.IntrahostHeterozygosity

/-- The observed heterozygosity of a barcode: the number `het` of heterozygous sites divided by
the number `nonMissing` of non-missing sites. It is meaningful for `nonMissing > 0`; by Lean's
division convention it is `0` when `nonMissing = 0`.

Source: W. Wong et al., "R_H: a genetic metric for measuring intrahost Plasmodium falciparum
relatedness and distinguishing cotransmission from superinfection", PNAS Nexus 1 (2022), pgac187,
Materials and methods, "R_H". -/
noncomputable def observedHeterozygosity (het nonMissing : ℕ) : ℝ :=
  het / nonMissing

/-- The heterozygosity of one pair of monogenomic barcodes: the number `discordant` of discordant
alleles divided by the number `comparable` of sites that are non-missing and homozygous in both.
It is meaningful for `comparable > 0`; by Lean's division convention it is `0` when
`comparable = 0`.

Source: W. Wong et al., "R_H: a genetic metric for measuring intrahost Plasmodium falciparum
relatedness and distinguishing cotransmission from superinfection", PNAS Nexus 1 (2022), pgac187,
Materials and methods, "R_H". -/
noncomputable def pairHeterozygosity (discordant comparable : ℕ) : ℝ :=
  discordant / comparable

/-- The estimate of `H_sup` from `m` drawn pairs of distinct monogenomic barcodes, where pair `i`
has `(pairs i).1` discordant alleles and `(pairs i).2` comparable sites: the mean of the pair
heterozygosities, averaging the per-pair ratios rather than pooling site counts. It is
meaningful for `m > 0`; by Lean's division convention it is `0` when `m = 0`.

The source draws the pairs, excluding identical haplotypes, from the same population and sampling
year, and averages repeated estimates of this kind.

Source: W. Wong et al., "R_H: a genetic metric for measuring intrahost Plasmodium falciparum
relatedness and distinguishing cotransmission from superinfection", PNAS Nexus 1 (2022), pgac187,
Materials and methods, "R_H" and "Evaluating R_H". -/
noncomputable def meanPairHeterozygosity {m : ℕ} (pairs : Fin m → ℕ × ℕ) : ℝ :=
  (∑ i, pairHeterozygosity (pairs i).1 (pairs i).2) / m

/-- The normalized intrahost heterozygosity `R_H = 1 - H_poly / H_sup` of a polygenomic sample
with observed heterozygosity `hPoly`, relative to the heterozygosity `hSup` expected of a
superinfection of complexity two. It is meaningful for `hSup > 0`; by Lean's division convention
it equals `1` when `hSup = 0`, a value that carries no information about relatedness.

Source: W. Wong et al., "R_H: a genetic metric for measuring intrahost Plasmodium falciparum
relatedness and distinguishing cotransmission from superinfection", PNAS Nexus 1 (2022), pgac187,
eq. (2). -/
noncomputable def rH (hPoly hSup : ℝ) : ℝ :=
  1 - hPoly / hSup

/-- For `k ≥ 1` and `0 ≤ p ≤ 1`, the probability `1 - p ^ k - (1 - p) ^ k` that a biallelic site
with allele frequency `p` is called heterozygous in an infection carrying `k` strains whose alleles
at that site are independent draws. Outside that range it is just the algebraic expression; for
`k = 0` it equals `-1`.

This single-site model is derived here. It is not the source's estimator, which samples whole
barcodes, excludes identical haplotypes and obtains its expectations by simulation. -/
noncomputable def unrelatedHeterozygosity (k : ℕ) (p : ℝ) : ℝ :=
  1 - p ^ k - (1 - p) ^ k

/-- For `k ≥ 2` strains, `unrelatedHeterozygosity k p / p` tends to `k` as `p → 0⁺`. -/
private theorem tendsto_inv_mul_unrelatedHeterozygosity {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun p : ℝ => p⁻¹ * unrelatedHeterozygosity k p) (𝓝[>] 0) (𝓝 k) := by
  have hd : HasDerivAt (unrelatedHeterozygosity k) (k : ℝ) 0 := by
    have h := ((hasDerivAt_pow k (0 : ℝ)).const_sub 1).sub
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow k)
    convert h using 1
    · funext p
      simp [unrelatedHeterozygosity]
    · simp [zero_pow (by omega : k - 1 ≠ 0)]
  have h0 : unrelatedHeterozygosity k 0 = 0 := by
    simp [unrelatedHeterozygosity, zero_pow (by omega : k ≠ 0)]
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (Set.mem_Ioi.mp hx).ne')
  refine hs.congr' (Eventually.of_forall fun p => ?_)
  rw [slope_def_field, h0, sub_zero, sub_zero, div_eq_inv_mul]

/-- **Expected `R_H` of superinfections.** In the model in which the `k` strains of an infection
are independent and a biallelic site with allele frequency `p` is heterozygous with probability
`unrelatedHeterozygosity k p`, take `H_sup = unrelatedHeterozygosity 2 p`. Then:

1. a superinfection of complexity two has `R_H = 0` for every `0 < p < 1`;
2. a superinfection of complexity three has `R_H = -1/2` for every `0 < p < 1`;
3. a superinfection of complexity four has `R_H → -1` as `p → 0⁺`;
4. for every `k ≥ 2`, the heterozygosity of `k` strains is asymptotically `k / 2` times that of
   two strains as `p → 0⁺`.

The source reports the expectations `0`, `-0.5` and `-1.0` for complexities two, three and four
from simulations of its 24-SNP barcode, whose sampling model excludes identical haplotypes; the
agreement of values does not identify the two models. The single-site model, the exact value for
complexity three, the limit statements and item 4 are derived here.

Source: W. Wong et al., "R_H: a genetic metric for measuring intrahost Plasmodium falciparum
relatedness and distinguishing cotransmission from superinfection", PNAS Nexus 1 (2022), pgac187,
Results and Figure 4A. -/
theorem rH_superinfection :
    (∀ p : ℝ, 0 < p → p < 1 →
      rH (unrelatedHeterozygosity 2 p) (unrelatedHeterozygosity 2 p) = 0) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      rH (unrelatedHeterozygosity 3 p) (unrelatedHeterozygosity 2 p) = -1 / 2) ∧
    Tendsto (fun p => rH (unrelatedHeterozygosity 4 p) (unrelatedHeterozygosity 2 p))
      (𝓝[>] 0) (𝓝 (-1)) ∧
    ∀ k : ℕ, 2 ≤ k → Tendsto
      (fun p => unrelatedHeterozygosity k p / unrelatedHeterozygosity 2 p) (𝓝[>] 0)
      (𝓝 ((k : ℝ) / 2)) := by
  have h2 (p : ℝ) : unrelatedHeterozygosity 2 p = 2 * p * (1 - p) := by
    unfold unrelatedHeterozygosity
    ring
  have hratio : ∀ k : ℕ, 2 ≤ k → Tendsto
      (fun p => unrelatedHeterozygosity k p / unrelatedHeterozygosity 2 p) (𝓝[>] 0)
      (𝓝 ((k : ℝ) / 2)) := by
    intro k hk
    have h := (tendsto_inv_mul_unrelatedHeterozygosity hk).div
      (tendsto_inv_mul_unrelatedHeterozygosity le_rfl) (by norm_num)
    rw [Nat.cast_ofNat] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun p (hp : 0 < p) => ?_)
    exact mul_div_mul_left _ _ (inv_ne_zero hp.ne')
  refine ⟨fun p hp hp1 => ?_, fun p hp hp1 => ?_, ?_, hratio⟩
  · have hne : unrelatedHeterozygosity 2 p ≠ 0 := by
      rw [h2]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hp.ne') (sub_ne_zero.mpr hp1.ne')
    simp [rH, div_self hne]
  · have h3 : unrelatedHeterozygosity 3 p = 3 * p * (1 - p) := by
      unfold unrelatedHeterozygosity
      ring
    have hq : (1 - p) ≠ 0 := sub_ne_zero.mpr hp1.ne'
    rw [rH, h3, h2]
    field_simp
    ring
  · have h := (hratio 4 (by norm_num)).const_sub 1
    norm_num at h
    exact h

end Domains.Biology.Epidemiology.IntrahostHeterozygosity
