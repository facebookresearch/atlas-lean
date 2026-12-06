/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial

/-! # Allele-frequency likelihood from read counts and hard genotype calls -/

@[expose] public noncomputable section

namespace WantedExt.Biology.AlleleFrequencyLikelihoodWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

/-- Reference-read probability for a heterozygote. -/
abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Equal sampling of the two homologues with symmetric allele-flip probability `ε`. -/
def readSuccess (ε : I) : Bool × Bool → I
  | (true, true) => unitInterval.symm ε
  | (false, false) => ε
  | _ => half

/-- One latent Hardy–Weinberg genotype, shared by all conditionally independent reads. -/
def readCountLaw (p ε : I) (t : ℕ) : PMF ℕ :=
  (iidGenotype (bernoulliMeasure true false p).toPMF).bind fun g =>
    (binomial t (readSuccess ε g)).toPMF

/-- Independent aggregate hard-call count and read counts at fixed depths. -/
def observedLaw (m : ℕ) (p ε : I) (n : ℕ) (t : Fin m → ℕ) :
    Measure (ℕ × (Fin m → ℕ)) :=
  (binomial (2 * n) p).prod (Measure.pi fun i => (readCountLaw p ε (t i)).toMeasure)

/-- Probability of the observed aggregate allele count and reference-read counts. -/
def likelihood (m : ℕ) (p ε : I) (n x : ℕ) (t r : Fin m → ℕ) : ℝ :=
  (observedLaw m p ε n t).real {(x, r)}

/-- Log-likelihood for frequency-based tests, with value `−∞` at zero likelihood. -/
def logLikelihood (m : ℕ) (p ε : I) (n x : ℕ) (t r : Fin m → ℕ) : EReal :=
  ENNReal.log (observedLaw m p ε n t {(x, r)})

/-- `B(k,n,q) = choose(n,k) q^k (1-q)^(n-k)`, by `binomial_real_singleton`. -/
abbrev B (k n : ℕ) (q : I) : ℝ := (binomial n q).real {k}

/-- At a biallelic SNP with reference frequency `p ∈ [0,1]`, Hardy–Weinberg genotypes
(`iidGenotype`, the product law of `offspring_apply`), `n` hard-called diploid individuals
contributing an aggregate `x` reference alleles among `2*n` chromosomes, and `m` further
individuals with `r i` reference reads among fixed `t i` reads, the observed-data likelihood
is the aggregate binomial mass times the three-genotype mixture for each read-only individual.
Individuals are independent; reads are independent conditional on their shared genotype.
Equal homologue sampling and symmetric per-read errors give success probabilities
`1-ε`, `1/2`, and `ε`, with `0 < ε < 1/2`.

Counts are feasible: `x ≤ 2*n` and `r i ≤ t i`. Index `i : Fin m` denotes the page's
individual `n+1+i`. Empty groups and zero depths are allowed. A population-frequency estimate
is any likelihood maximizer on the closed interval, including endpoints and allowing ties.
The log-likelihood is the ordinary real logarithm at positive likelihood and `−∞` at zero.

Source: I. Mathieson, I. Lazaridis, N. Rohland et al., "Genome-wide patterns of selection
in 230 ancient Eurasians", Nature 528 (2015), 499–503, Methods "Genome-wide scan for
selection", https://doi.org/10.1038/nature16152. -/
public theorem_wanted observedLaw_likelihood (n m x : ℕ) (t r : Fin m → ℕ) (ε : I)
    (hε : (ε : ℝ) ∈ Set.Ioo 0 (1 / 2)) (hx : x ≤ 2 * n) (hr : ∀ i, r i ≤ t i) :
    (∀ p : I, likelihood m p ε n x t r = B x (2 * n) p * ∏ i,
      ((p : ℝ) ^ 2 * B (r i) (t i) (unitInterval.symm ε) +
        2 * p * (1 - p) * B (r i) (t i) half +
        (1 - (p : ℝ)) ^ 2 * B (r i) (t i) ε)) ∧
    (∃ pHat : I, ∀ p : I, likelihood m p ε n x t r ≤ likelihood m pHat ε n x t r) ∧
    (∀ p : I, logLikelihood m p ε n x t r =
      if likelihood m p ε n x t r = 0 then ⊥
      else (Real.log (likelihood m p ε n x t r) : EReal))

end WantedExt.Biology.AlleleFrequencyLikelihoodWanted
