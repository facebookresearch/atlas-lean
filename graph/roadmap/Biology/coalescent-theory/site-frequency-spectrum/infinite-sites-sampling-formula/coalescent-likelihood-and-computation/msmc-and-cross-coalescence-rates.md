# Multiple sequentially Markov coalescent: first-coalescence hidden state

Schiffels and Durbin (2014) extend pairwise sequentially Markov inference to $M$ haplotypes by summarizing the genealogy at each position by the time to the first coalescence among the sampled sequences, together with the identities of the two sequences involved, and by the total length of the singleton branches; along the genome these hidden states follow approximate transition and emission rates derived from the SMC′ (their Results and Online Methods). Population size is a piecewise constant function of time estimated by maximum likelihood. At constant population size $N_0$, the mean first coalescence time is $2/(M(M - 1))$ in units of $2N_0$ generations, so more haplotypes reach more recent times: two haplotypes resolve roughly 40 kya to 3 Mya, four 8 kya to 300 kya, and eight 2 kya to 50 kya in their simulations (Figure 2a). Within- and cross-population coalescence rates and the relative cross-coalescence rate, with its values near one before a split and zero after isolation, are stated in [MSMC2: pairwise composite likelihood under the sequentially Markovian coalescent](../../../two-locus-coalescent/multiple-sequentially-markovian-coalescent/msmc2-pairwise-composite-likelihood.md), and their reading as a time-dependent migration model in the [time-dependent isolation–migration model fitted to coalescence rates](../../../structured-coalescent/time-dependent-isolation-migration-fit-to-coalescence-rates.md). With the first-coalescence model, in simulated splits 10 kya and 100 kya, eight haplotypes recover the recent split better and four the older one, and migration after a split raises the estimated relative cross-coalescence rate (Figure 2b, Supplementary Figure 2c).

## Depends on


- [MSMC2: pairwise composite likelihood under the sequentially Markovian coalescent](../../../two-locus-coalescent/multiple-sequentially-markovian-coalescent/msmc2-pairwise-composite-likelihood.md)
- [MSMC: first-coalescence hidden Markov model and time law for variable rates](../../../genomic-inference-of-genealogies-and-demography/msmc-first-coalescence-and-cross-coalescence/msmc-first-coalescence-hidden-markov-model.md)
- [Pairwise sequentially Markov coalescents SMC and SMC′](../../../two-locus-coalescent/sequentially-markov-coalescent-smc-smc-pairwise.md)
- [The single-population MSMC transition kernel](msmc-single-population-transition.md)
- [The MSMC no-mutation emission weight](msmc-no-mutation-emission.md)
- [The MSMC emission weight for a singleton in the first pair](msmc-first-pair-singleton-emission.md)

## Expansion

1. Complete the emission specification for $M>2$: singleton outside the first pair, higher-frequency variant, double mutation, missing data, and averaging over observations compatible with ambiguous phase. Distinguish the emission rule for $M=2$.
2. Specify the modification to the SMC′ transition kernel for samples from distinct subpopulations with different within- and cross-population coalescence rates.

## Proof depends on

- [The first-coalescence time law at constant population size](msmc-first-coalescence-time-law.md)

## Sources

- S. Schiffels and R. Durbin, Inferring human population size and separation history from multiple genome sequences, Nat. Genet. 46 (2014), 919–925, Results (Figures 1–2) and Online Methods. <https://doi.org/10.1038/ng.3015>
