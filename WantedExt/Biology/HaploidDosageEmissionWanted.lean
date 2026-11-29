/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted

open scoped ENNReal

/-- Four binary alleles, ordered as `((1A, 1B), (2A, 2B))`; `true` is the alternative allele. -/
abbrev Genotype := (Bool × Bool) × (Bool × Bool)

/-- Four haploid dosages, ordered as `((1A, 1B), (2A, 2B))`. -/
abbrev Dosages := (ℝ × ℝ) × (ℝ × ℝ)

/-- `none` is state 0. States 1–4 are respectively `some (true, true)`,
`some (true, false)`, `some (false, true)`, `some (false, false)`;
`true` selects haplotype A and `false` selects B in each individual. -/
abbrev State := Option (Bool × Bool)

/-- The Bernoulli allele law with alternative-allele frequency `p`. -/
noncomputable def alleleLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun a => ENNReal.ofReal (if a then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp)

/-- The four independent population alleles. Random union of gametes from homozygous parents
with allele law `alleleLaw p` gives the Hardy–Weinberg law in each individual. -/
noncomputable def referencePrior (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Genotype := by
  let G := (alleleLaw p hp0 hp1).map fun a => (a, a)
  let H := MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring G
  refine PMF.ofFintype (fun g =>
    (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete G g.1.1 *
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete G g.1.2) *
    (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete G g.2.1 *
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete G g.2.2)) ?_
  simp_rw [← MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring_apply G]
  rw [Fintype.sum_prod_type]
  have hsum : ∑ a, H a = 1 := by simpa only [tsum_fintype] using H.tsum_coe
  change ∑ a, ∑ b, H a * H b = 1
  simp_rw [← Finset.mul_sum, hsum, mul_one]
  exact hsum

/-- Place the shared allele in haplotype A when `isA` is true, and in B otherwise. -/
def phasedPair (isA shared unshared : Bool) : Bool × Bool :=
  if isA then (shared, unshared) else (unshared, shared)

/-- The non-IBD state uses the population prior. An IBD state draws its shared allele once,
and draws the two unshared alleles independently from the same population. -/
noncomputable def stateLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State → PMF Genotype
  | none => referencePrior p hp0 hp1
  | some (i, j) =>
    (alleleLaw p hp0 hp1).bind fun a =>
      (alleleLaw p hp0 hp1).bind fun b =>
        (alleleLaw p hp0 hp1).map fun c => (phasedPair i a b, phasedPair j a c)

/-- A Bernoulli posterior factor for an already-given haploid dosage. -/
def dosageFactor (x : ℝ) (a : Bool) : ℝ := if a then x else 1 - x

/-- The product-posterior approximation for the four latent alleles. -/
def productPosterior (x : Dosages) (g : Genotype) : ℝ :=
  dosageFactor x.1.1 g.1.1 * dosageFactor x.1.2 g.1.2 *
    dosageFactor x.2.1 g.2.1 * dosageFactor x.2.2 g.2.2

/-- Marginalize the conditional observation law over the state's latent-allele law.
`K g true` is the probability of the given observation conditional on `g`;
`false` collects the other observations. -/
noncomputable def likelihood (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : Genotype → PMF Bool) (s : State) : ℝ :=
  ∑ g, (K g true).toReal * (stateLaw p hp0 hp1 s g).toReal

/-- The finite Bayes marginalization score after removing the observation factor. -/
noncomputable def bayesScore (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Dosages) (s : State) : ℝ :=
  ∑ g, productPosterior x g / (referencePrior p hp0 hp1 g).toReal *
    (stateLaw p hp0 hp1 s g).toReal

/-- **Haploid-dosage emission likelihoods**: for `0 < p < 1` and four dosages in `[0,1]`,
assume that Bayes conditioning under the independent population prior and observation kernel
`K` has the four-factor product posterior. Marginalizing under each IBD state gives the same
positive observation factor times its Bayes score. The non-IBD score is one; the score for
haplotypes sharing one population allele is `xᵢ xⱼ / p + (1 - xᵢ) (1 - xⱼ) / (1 - p)`.
These scores are also the likelihood ratios against non-IBD. In particular, state 1 with
`x₁A = x₂A = 1` has likelihood ratio `1 / p`.

Source: H. Ringbauer, Y. Huang, A. Akbari, S. Mallick, I. Olalde, N. Patterson and D. Reich,
"Accurate detection of identity-by-descent segments in human ancient DNA", Nature Genetics 56
(2024), Methods, "Emission probabilities", Equations 2–8,
https://doi.org/10.1038/s41588-023-01582-w, PMCID: PMC10786714. -/
public theorem_wanted likelihood_eq_bayesScore (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (x : Dosages) (hx1A : x.1.1 ∈ Set.Icc 0 1) (hx1B : x.1.2 ∈ Set.Icc 0 1)
    (hx2A : x.2.1 ∈ Set.Icc 0 1) (hx2B : x.2.2 ∈ Set.Icc 0 1)
    (K : Genotype → PMF Bool) (hD : 0 < likelihood p hp0.le hp1.le K none)
    (hposterior : ∀ g,
      (referencePrior p hp0.le hp1.le g).toReal * (K g true).toReal /
        likelihood p hp0.le hp1.le K none = productPosterior x g) :
    ∀ s : State,
      let score := match s with
        | none => (1 : ℝ)
        | some (i, j) =>
          let xi := if i then x.1.1 else x.1.2
          let xj := if j then x.2.1 else x.2.2
          xi * xj / p + (1 - xi) * (1 - xj) / (1 - p)
      likelihood p hp0.le hp1.le K s =
          likelihood p hp0.le hp1.le K none * bayesScore p hp0.le hp1.le x s ∧
        bayesScore p hp0.le hp1.le x s = score ∧
        likelihood p hp0.le hp1.le K s / likelihood p hp0.le hp1.le K none = score

end WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
