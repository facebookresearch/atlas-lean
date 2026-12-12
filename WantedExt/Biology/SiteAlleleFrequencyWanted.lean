/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Domains.Biology.StatisticalGenetics.GenotypeLikelihood

@[expose] public section

namespace WantedExt.Biology.SiteAlleleFrequencyWanted

open MeasureTheory ProbabilityTheory GenotypeLikelihoodWanted
open scoped unitInterval

/-- Independent binomial reference dosages followed by the conditional joint read law.
The first coordinate records dosages and the second records reads. -/
noncomputable def genotypeReadLaw (n : ℕ) (m k : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) :
    Measure ((Fin n → ℕ) × ((i : Fin n) → Fin (k i) → Bool)) :=
  (Measure.pi fun i : Fin n => binomial (m i) ψ).bind fun g =>
    (jointReadLaw n m g k ε).map (fun r => (g, r))

/-- The real mass, under the joint dosage-and-read measure, of the event that every sample has its
observed ordered read vector. -/
noncomputable def siteLikelihood (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) : ℝ :=
  (genotypeReadLaw n m k ε ψ).real
    {x | x.2 = fun i => orderedReads (k i) (l i)}

/-- Expected total reference dosage conditional on the observed reads, divided by total
ploidy. This is the allele-frequency EM step when the conditioning event has positive
probability and total ploidy is positive. -/
noncomputable def emStep (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval) (ψ : unitInterval) : ℝ :=
  1 / (∑ i, (m i : ℝ)) *
    ∫ x, (∑ i, (x.1 i : ℝ)) ∂(cond (genotypeReadLaw n m k ε ψ)
      {x | x.2 = fun i => orderedReads (k i) (l i)})

/-- Site allele frequency likelihood and its EM iteration, bundled as a pair of functions
with their defining conditions. The first function is the probability of the observed reads
under independent Hardy–Weinberg binomial dosages, and is specified by the product of the
sample likelihood sums. The second is the conditional expected total reference dosage
normalized by total ploidy, specified by the sum of posterior weighted likelihood ratios.
Its value at the current frequency is the next EM iterate.

Here `L i g` is the conditional probability of sample `i`'s ordered biallelic reads from
`readLaw`, and `f m g ψ` is the binomial mass from
`ProbabilityTheory.binomial_real_singleton`. Sample ploidies are positive integers and
`l i ≤ k i`. Error probabilities and allele frequencies include both endpoints of `[0, 1]`,
and read coverage may be zero. The likelihood is specified for every frequency; the EM
function is specified only when total ploidy and all sample likelihood denominators are
positive. Its values outside that domain are unrestricted.

Source: ATLAS, "Site allele frequency likelihood and its EM iteration",
https://github.com/facebookresearch/atlas-lean; H. Li, "A statistical framework for SNP
calling, mutation discovery, association mapping and population genetical parameter
estimation from sequencing data", Bioinformatics 27 (2011), 2987–2993, Section 2.3.1,
Equations (3)–(5), https://doi.org/10.1093/bioinformatics/btr509. -/
public def_wanted site_allele_frequency_likelihood_em (n : ℕ) (m k l : Fin n → ℕ)
    (ε : (i : Fin n) → Fin (k i) → unitInterval)
    (hm : ∀ i, 1 ≤ m i) (hl : ∀ i, l i ≤ k i) :
    let M : ℝ := ∑ i, (m i : ℝ)
    let L : Fin n → ℕ → ℝ := fun i g =>
      (readLaw (m i) g (k i) (ε i)).real {orderedReads (k i) (l i)}
    let f : ℕ → ℕ → unitInterval → ℝ := fun m g ψ =>
      (m.choose g : ℝ) * (ψ : ℝ) ^ g * (1 - (ψ : ℝ)) ^ (m - g)
    { model : (unitInterval → ℝ) × (unitInterval → ℝ) //
      (∀ ψ : unitInterval, model.1 ψ = siteLikelihood n m k l ε ψ ∧
        model.1 ψ = ∏ i, ∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ) ∧
      (∀ (ψ : unitInterval) (hM : 0 < M)
        (hden : ∀ i, 0 < ∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ),
        model.2 ψ = emStep n m k l ε ψ ∧
        model.2 ψ = 1 / M *
          ∑ i, (∑ g ∈ Finset.range (m i + 1), (g : ℝ) * L i g * f (m i) g ψ) /
            (∑ g ∈ Finset.range (m i + 1), L i g * f (m i) g ψ)) }

end WantedExt.Biology.SiteAlleleFrequencyWanted
