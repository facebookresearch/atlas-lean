# Population genetics: mathematical papers

Read the [guide in the Biology graph](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md) for the mathematical overview, its prerequisites, and the complete chronological bibliography.

## Evolutionary genetics courses

Start with [Undergraduate: count copies before pooling groups](../../../blueprint/roadmap/Biology/population-genetics/reading-allele-counts/undergraduate.md), or enter [Graduate: condition on the generation](../../../blueprint/roadmap/Biology/population-genetics/reading-allele-counts/graduate.md) if you already know the undergraduate exit skills and conditional expectation. Each route links to its own examples and prerequisites.

### Reuse and gaps by unit

The links below go to source modules, not claims of proof by a reading guide. Where a namespace prefix is given, append the named declaration after a dot. The counts in both routes are invented, not empirical results.

- **Undergraduate 1, counts.** Planned modeling exercise: represent a genotype table by three natural counts, require positive total, and tally copies before discarding the pairing. Do not infer random mating from a count.
- **Undergraduate 2, sampling and mating.** For the binomial count law import `Mathlib.Probability.Distributions.Binomial`: `ProbabilityTheory.binomial` and `ProbabilityTheory.integral_of_hasLaw_binomial`. For count variance import [`MathlibExt.Probability.Distributions.BinomialMoments`](../../../MathlibExt/Probability/Distributions/BinomialMoments.lean): `ProbabilityTheory.variance_of_hasLaw_binomial`. The sample-frequency moments divide these count moments by the appropriate power of the positive sample size. Separately, import [`Domains.Biology.PopulationGenetics.HardyWeinberg`](../../../Domains/Biology/PopulationGenetics/HardyWeinberg.lean); in `MathlibExt.Biology.PopulationGenetics.HardyWeinberg`, reuse `offspring_true_true`, `offspring_heterozygote` and `offspring_false_false` for the three random-union probabilities. They do not describe a realized table.
- **Undergraduate 3, distinct processes.** Mutation and migration are planned total-probability exercises, not proofs about an organism. For the neutral transition import [`Domains.Biology.PopulationGenetics.WrightFisherChain`](../../../Domains/Biology/PopulationGenetics/WrightFisherChain.lean); in `MathlibExt.Biology.PopulationGenetics.WrightFisherChain`, `wrightFisher_prob_eq_binomial` identifies a transition row, not an observation design.
- **Undergraduate 4, pooling.** Import [`Domains.Biology.PopulationGenetics.FStatistics`](../../../Domains/Biology/PopulationGenetics/FStatistics.lean). `MathlibExt.Biology.PopulationGenetics.FStatistics.wahlund` proves the finite weighted identity when weights sum to one; nonnegative weights and frequencies in the unit interval give its population interpretation. Whether a real survey shows a residual within-site deficit is an empirical question, not a theorem.
- **Graduate 1–2, moments and absorption.** With the same chain import and namespace, `sum_prob_mul_wrightFisher` is the count mean in a row; `sum_prob_mul_heterozygosity` and `sum_matPow_mul_heterozygosity` give one-step and iterated decay. For frequency variance with at least two copies, specialize `Domains.Biology.PopulationGenetics.WrightFisherDriftMoments.independent_drift_moments` from the [module of the same prefix](../../../Domains/Biology/PopulationGenetics/WrightFisherDriftMoments.lean) to one locus and one generation. Import [`Domains.Biology.PopulationGenetics.WrightFisherChainConstruction`](../../../Domains/Biology/PopulationGenetics/WrightFisherChainConstruction.lean) for `measure_markovChainMeasure_exists_absorbed` and `measureReal_markovChainMeasure_exists_eq_last` in the chain namespace, for the constructed path law.
- **Graduate 3, time scale.** Import [`Domains.Biology.PopulationGenetics.Coalescent.Kingman`](../../../Domains/Biology/PopulationGenetics/Coalescent/Kingman.lean). `MathlibExt.Biology.PopulationGenetics.Coalescent.tendsto_noCoalProb_pow_floor` gives the first-collision survival limit for fixed lineage count; take two lineages. It does not assert convergence of the entire frequency process.
- **Graduate 4, identification.** Planned observation-model exercise: marginalize independently redrawn group labels and exhibit two parameter sets with equal count laws. This is structural nonidentifiability, distinct from a noisy estimate in a finite sample.
- **Graduate 5, connecting the two levels.** The [two-stage observation variance](../../../blueprint/roadmap/Biology/population-genetics/reading-allele-counts/observation-after-drift.md) is planned mathematics. The graduate frontier is **formalization debt**, not an unsolved theorem or an empirical claim. Compose the transition row for $M=2N$ copies in $N\ge1$ diploid individuals with an observation row for $n\ge1$ draws, and use the conditional second moment. No one-stage theorem is credited for this composition. Neither course adds a Lean declaration.

The [pinned Mathlib PMF constructions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProbabilityMassFunction/Constructions.lean) offer `PMF.map` for pushing a PMF forward. The existing transition-row theorem instead uses the measure-valued [`ProbabilityTheory.binomial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Binomial.lean); a later proof can reuse it without introducing another binomial definition. No CSLib or Physlib result is needed.

## Bibliography by year

### 2002

[Publications from 2002](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2002).

### 2003

[Publications from 2003](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2003).

### 2004

[Publications from 2004](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2004).

### 2005

[Publications from 2005](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2005).

### 2006

[Publications from 2006](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2006).

### 2008

[Publications from 2008](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2008).

### 2009

[Publications from 2009](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2009).

### 2010

[Publications from 2010](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2010).

### 2011

[Publications from 2011](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2011).

### 2012

[Publications from 2012](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2012).

### 2013

[Publications from 2013](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2013).

### 2014

[Publications from 2014](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2014).

### 2015

[Publications from 2015](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2015).

### 2016

[Publications from 2016](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2016).

### 2017

[Publications from 2017](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2017).

### 2018

[Publications from 2018](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2018).

### 2019

[Publications from 2019](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2019).

### 2020

[Publications from 2020](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2020).

### 2021

[Publications from 2021](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2021).

### 2022

[Publications from 2022](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2022).

### 2023

[Publications from 2023](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2023).

### 2024

[Publications from 2024](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2024).

### 2025

[Publications from 2025](../../../blueprint/roadmap/Biology/population-genetics/inbreeding-and-regular-systems-of-mating/population-genetics-reading-guide.md#2025).
