/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.HaploidDosageState

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Haploid-dosage emission likelihoods

Four phased alleles have an independent population prior. IBD states share one population
allele, while the remaining alleles are independent. The main theorem assumes that Bayes
conditioning of the observation kernel under the reference prior yields the product posterior.

## Main results

* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.Genotype`:
  the four phased alleles.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.Dosages`:
  the four posterior alternative-allele probabilities.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.alleleLaw`:
  the population allele law.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.referencePrior`:
  the independent population prior.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.phasedPair`:
  placement of a shared allele.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.stateLaw`:
  the latent-allele law of each state.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.dosageFactor`:
  one posterior factor.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.productPosterior`:
  the four-factor posterior.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.likelihood`:
  the marginal observation likelihood.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.bayesScore`:
  the finite Bayes score.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.likelihood_eq_bayesScore`:
  the likelihood factorization, explicit scores, and likelihood ratios for a positive non-IBD
  likelihood, a population frequency in `(0,1)`, dosages in `[0,1]`, and the Bayes posterior
  hypothesis.

The private helpers compute real masses, establish positivity and posterior normalization,
and evaluate the state scores:

* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.alleleLaw_toReal`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.gamete_homozygotes`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.referencePrior_toReal`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.referencePrior_pos`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.productPosterior_sum`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.stateLaw_some_toReal`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.bayesScore_none`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.stateLaw_ratio`.
* `WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted.bayesScore_some`.

Source: H. Ringbauer, Y. Huang, A. Akbari, S. Mallick, I. Olalde, N. Patterson and D. Reich,
"Accurate detection of identity-by-descent segments in human ancient DNA", Nature Genetics 56
(2024), Methods, "Emission probabilities", Equations 4–8,
https://doi.org/10.1038/s41588-023-01582-w, PMCID: PMC10786714.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted

open scoped ENNReal

/-- Four binary alleles, ordered as `((1A, 1B), (2A, 2B))`; `true` is the alternative allele. -/
abbrev Genotype := (Bool × Bool) × (Bool × Bool)

/-- Four haploid dosages, ordered as `((1A, 1B), (2A, 2B))`. -/
abbrev Dosages := (ℝ × ℝ) × (ℝ × ℝ)

/-- The Bernoulli allele law with alternative-allele frequency `p`. -/
noncomputable def alleleLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun a => ENNReal.ofReal (if a then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp)

/-- The four population alleles: the two individuals are independent, and each has the
Hardy–Weinberg law `offspring G` of random union of gametes from homozygous parents `G` with
allele law `alleleLaw p`. -/
noncomputable def referencePrior (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Genotype :=
  MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype
    (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring
      ((alleleLaw p hp0 hp1).map fun a => (a, a)))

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

/-- A Bernoulli posterior factor for an already-given haploid dosage `x`: `x` when the allele
is the alternative allele (`true`), and `1 - x` otherwise. -/
def dosageFactor (x : ℝ) (a : Bool) : ℝ := if a then x else 1 - x

/-- The product-posterior approximation for the four latent alleles: the product over the four
haplotypes `h` of `x_h` if `g_h` is the alternative allele and `1 - x_h` otherwise. -/
def productPosterior (x : Dosages) (g : Genotype) : ℝ :=
  dosageFactor x.1.1 g.1.1 * dosageFactor x.1.2 g.1.2 *
    dosageFactor x.2.1 g.2.1 * dosageFactor x.2.2 g.2.2

/-- Marginalize the conditional observation law over the state's latent-allele law.
`K g true` is the probability of the given observation conditional on `g`;
`false` collects the other observations. -/
noncomputable def likelihood (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : Genotype → PMF Bool) (s : State) : ℝ :=
  ∑ g, (K g true).toReal * (stateLaw p hp0 hp1 s g).toReal

/-- The finite Bayes marginalization score after removing the observation factor: the sum over
the 16 genotypes `g` of `P(g | D) / P(g) * P(g | s)`, where `P(g | D)` is the product posterior,
`P(g)` the reference prior and `P(g | s)` the state's latent-allele law. -/
noncomputable def bayesScore (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Dosages) (s : State) : ℝ :=
  ∑ g, productPosterior x g / (referencePrior p hp0 hp1 g).toReal *
    (stateLaw p hp0 hp1 s g).toReal

private theorem alleleLaw_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Bool) :
    (alleleLaw p hp0 hp1 a).toReal = dosageFactor p a := by
  change (ENNReal.ofReal (dosageFactor p a)).toReal = dosageFactor p a
  apply ENNReal.toReal_ofReal
  cases a
  · exact sub_nonneg.mpr hp1
  · exact hp0

private theorem gamete_homozygotes (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete
      ((alleleLaw p hp0 hp1).map fun a => (a, a)) = alleleLaw p hp0 hp1 := by
  rw [MathlibExt.Biology.PopulationGenetics.HardyWeinberg.gamete, PMF.bind_map]
  have h : (MathlibExt.Biology.PopulationGenetics.HardyWeinberg.transmit ∘
      fun a : Bool => (a, a)) = (PMF.pure : Bool → PMF Bool) := by
    funext a
    have hconst : (fun b : Bool => cond b a a) = Function.const Bool a := by
      funext b
      cases b <;> rfl
    simp only [Function.comp_apply,
      MathlibExt.Biology.PopulationGenetics.HardyWeinberg.transmit, hconst, PMF.map_const]
  rw [h, PMF.bind_pure]

private theorem referencePrior_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Genotype) :
    (referencePrior p hp0 hp1 g).toReal = productPosterior ((p, p), (p, p)) g := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  simp only [referencePrior,
    MathlibExt.Biology.PopulationGenetics.HardyWeinberg.iidGenotype_apply,
    MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring_apply,
    gamete_homozygotes, ENNReal.toReal_mul, alleleLaw_toReal, productPosterior]
  ring

private theorem referencePrior_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (g : Genotype) : 0 < (referencePrior p hp0.le hp1.le g).toReal := by
  have hfactor : ∀ a : Bool, 0 < dosageFactor p a := by
    intro a
    cases a
    · exact sub_pos.mpr hp1
    · exact hp0
  rw [referencePrior_toReal, productPosterior]
  exact mul_pos (mul_pos (mul_pos (hfactor _) (hfactor _)) (hfactor _)) (hfactor _)

private theorem productPosterior_sum (x : Dosages)
    (hx1A : x.1.1 ∈ Set.Icc 0 1) (hx1B : x.1.2 ∈ Set.Icc 0 1)
    (hx2A : x.2.1 ∈ Set.Icc 0 1) (hx2B : x.2.2 ∈ Set.Icc 0 1) :
    ∑ g : Genotype, productPosterior x g = 1 := by
  have hsum (z : ℝ) (hz : z ∈ Set.Icc 0 1) : ∑ a : Bool, dosageFactor z a = 1 := by
    have h := congrArg ENNReal.toReal (alleleLaw z hz.1 hz.2).tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a)] at h
    simpa only [alleleLaw_toReal, ENNReal.toReal_one] using h
  simp only [productPosterior, Fintype.sum_prod_type, ← Finset.mul_sum,
    hsum x.1.1 hx1A, hsum x.1.2 hx1B, hsum x.2.1 hx2A, hsum x.2.2 hx2B, mul_one]

private theorem stateLaw_some_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Bool) (g : Genotype) :
    (stateLaw p hp0 hp1 (some (i, j)) g).toReal =
      if (if i then g.1.1 else g.1.2) = (if j then g.2.1 else g.2.2) then
        dosageFactor p (if i then g.1.1 else g.1.2) *
          dosageFactor p (if i then g.1.2 else g.1.1) *
          dosageFactor p (if j then g.2.2 else g.2.1)
      else 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [stateLaw, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      phasedPair, ENNReal.toReal_mul, alleleLaw_toReal, dosageFactor, mul_assoc]

private theorem bayesScore_none (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : Dosages)
    (hx1A : x.1.1 ∈ Set.Icc 0 1) (hx1B : x.1.2 ∈ Set.Icc 0 1)
    (hx2A : x.2.1 ∈ Set.Icc 0 1) (hx2B : x.2.2 ∈ Set.Icc 0 1) :
    bayesScore p hp0.le hp1.le x none = 1 := by
  simp only [bayesScore, stateLaw, div_mul_cancel₀ _ (referencePrior_pos p hp0 hp1 _).ne']
  exact productPosterior_sum x hx1A hx1B hx2A hx2B

private theorem stateLaw_ratio (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (i j : Bool) (g : Genotype) :
    (stateLaw p hp0.le hp1.le (some (i, j)) g).toReal /
        (referencePrior p hp0.le hp1.le g).toReal =
      if (if i then g.1.1 else g.1.2) = (if j then g.2.1 else g.2.2) then
        1 / dosageFactor p (if i then g.1.1 else g.1.2)
      else 0 := by
  rw [stateLaw_some_toReal, referencePrior_toReal]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [productPosterior, dosageFactor] <;>
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne']

private theorem bayesScore_some (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (x : Dosages) (i j : Bool) :
    bayesScore p hp0.le hp1.le x (some (i, j)) =
      (if i then x.1.1 else x.1.2) * (if j then x.2.1 else x.2.2) / p +
        (1 - (if i then x.1.1 else x.1.2)) *
          (1 - (if j then x.2.1 else x.2.2)) / (1 - p) := by
  have hterm (g : Genotype) :
      productPosterior x g / (referencePrior p hp0.le hp1.le g).toReal *
          (stateLaw p hp0.le hp1.le (some (i, j)) g).toReal =
        productPosterior x g *
          (if (if i then g.1.1 else g.1.2) = (if j then g.2.1 else g.2.2) then
            1 / dosageFactor p (if i then g.1.1 else g.1.2) else 0) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, stateLaw_ratio p hp0 hp1 i j g]
  simp only [bayesScore, hterm]
  cases i <;> cases j <;>
    simp [productPosterior, dosageFactor, Fintype.sum_prod_type] <;>
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne'] <;> ring

/-- **Haploid-dosage emission likelihoods**: for `0 < p < 1` and four dosages in `[0,1]`,
assume that Bayes conditioning under the independent population prior and observation kernel
`K` has the four-factor product posterior. Marginalizing under each IBD state gives the same
positive observation factor times its Bayes score. The non-IBD score is one; the score for
haplotypes sharing one population allele is `xᵢ xⱼ / p + (1 - xᵢ) (1 - xⱼ) / (1 - p)`.
These scores are also the likelihood ratios against non-IBD. In particular, state 1 with
`x₁A = x₂A = 1` has likelihood ratio `1 / p`.

Source: H. Ringbauer, Y. Huang, A. Akbari, S. Mallick, I. Olalde, N. Patterson and D. Reich,
"Accurate detection of identity-by-descent segments in human ancient DNA", Nature Genetics 56
(2024), Methods, "Emission probabilities", Equations 4–8,
https://doi.org/10.1038/s41588-023-01582-w, PMCID: PMC10786714. -/
public theorem likelihood_eq_bayesScore (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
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
    := by
  have hfactor (s : State) : likelihood p hp0.le hp1.le K s =
      likelihood p hp0.le hp1.le K none * bayesScore p hp0.le hp1.le x s := by
    have hkernel (g : Genotype) : (K g true).toReal =
        likelihood p hp0.le hp1.le K none *
          (productPosterior x g / (referencePrior p hp0.le hp1.le g).toReal) := by
      have h := (div_eq_iff hD.ne').mp (hposterior g)
      rw [← mul_div_assoc]
      apply (eq_div_iff (referencePrior_pos p hp0 hp1 g).ne').mpr
      calc
        (K g true).toReal * (referencePrior p hp0.le hp1.le g).toReal =
            productPosterior x g * likelihood p hp0.le hp1.le K none := by
          simpa only [mul_comm] using h
        _ = likelihood p hp0.le hp1.le K none * productPosterior x g := mul_comm _ _
    change (∑ g, (K g true).toReal * (stateLaw p hp0.le hp1.le s g).toReal) =
      likelihood p hp0.le hp1.le K none *
        ∑ g, productPosterior x g / (referencePrior p hp0.le hp1.le g).toReal *
          (stateLaw p hp0.le hp1.le s g).toReal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [hkernel, mul_assoc]
  intro s
  refine ⟨hfactor s, ?_⟩
  have hscore : bayesScore p hp0.le hp1.le x s =
      match s with
      | none => (1 : ℝ)
      | some (i, j) =>
        (if i then x.1.1 else x.1.2) * (if j then x.2.1 else x.2.2) / p +
          (1 - (if i then x.1.1 else x.1.2)) *
            (1 - (if j then x.2.1 else x.2.2)) / (1 - p) := by
    cases s with
    | none => exact bayesScore_none p hp0 hp1 x hx1A hx1B hx2A hx2B
    | some ij => exact bayesScore_some p hp0 hp1 x ij.1 ij.2
  refine ⟨hscore, ?_⟩
  rw [hfactor, mul_div_cancel_left₀ _ hD.ne']
  exact hscore

end WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
