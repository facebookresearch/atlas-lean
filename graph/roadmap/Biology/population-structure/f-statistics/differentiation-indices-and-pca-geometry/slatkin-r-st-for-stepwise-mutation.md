# Slatkin's R_ST and its coalescent characterisation under stepwise mutation

Under stepwise mutation, the mean squared repeat-length difference between two genes is proportional to their coalescence time, so Slatkin's $R_{ST}$ equals a ratio of mean coalescence times, free of the mutation rate.

Consider a subdivided population and microsatellite loci evolving under the symmetric generalised stepwise mutation model: along each lineage, mutations occur at rate $\mu$ and add independent integer steps of mean $0$ and variance $\sigma^2 \lt \infty$. For two genes with coalescence time $T$ let $\Delta$ be their difference in repeat number. Let $\bar S_W$ and $\bar S$ be the expected squared differences for two genes from the same deme and from the whole population, and $\bar T_W$, $\bar T$ the corresponding mean coalescence times. Assume $\mu \gt 0$, $\sigma^2 \gt 0$, $0 \lt \bar T \lt \infty$ and $\bar T_W \lt \infty$ (as in any finite structured model with irreducible migration), so that $0 \lt \bar S \lt \infty$; if $\mu\sigma^2 = 0$ all genes have equal repeat numbers and $R_{ST}$ is undefined.

**Theorem (Slatkin, 1995).** $\mathbb E[\Delta^2 \mid T] = 2\mu\sigma^2T$, hence $\bar S_W = 2\mu\sigma^2\bar T_W$, $\bar S = 2\mu\sigma^2\bar T$ and

$$
R_{ST} := \frac{\bar S - \bar S_W}{\bar S} = \frac{\bar T - \bar T_W}{\bar T}.
$$

In particular $R_{ST}$ does not depend on $\mu$ or $\sigma^2$, and in any structured coalescent model it can be computed from mean coalescence times, in parallel with the coalescent expression for $F_{ST}$ under low mutation.

## Depends on

- [Identity in state of two genes under the stepwise mutation model](../../../population-genetics/allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/identity-in-state-under-stepwise-mutation.md)
- [Slatkin's $F_{ST}$ for the finite island model](../../../coalescent-theory/structured-coalescent/slatkin-fst.md)

## Proof depends on

- [Average squared distance clock under the generalized stepwise mutation model](../../../molecular-evolution/origination-fixation-dynamics/germline-de-novo-mutation-rates/microsatellite-average-squared-distance/asd-clock-under-the-generalized-stepwise-mutation-model.md)
- [Infinite-sites mutation on the Kingman genealogy](../../../coalescent-theory/site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/kingman-mutation-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The generalised stepwise mutation model and the compound Poisson law of repeat differences given $T$.
2. Expression of within- and total squared differences through mean coalescence times.
3. Definition of $R_{ST}$, its mutation-rate independence and evaluation in structured models.

## Sources

- [Slatkin, *A measure of population subdivision based on microsatellite allele frequencies*, Genetics (1995)](https://doi.org/10.1093/genetics/139.1.457)
