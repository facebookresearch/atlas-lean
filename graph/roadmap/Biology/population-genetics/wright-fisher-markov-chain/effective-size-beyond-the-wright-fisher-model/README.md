# Effective size beyond the Wright–Fisher model

Effective population sizes under changing population size and their limits as summaries of genetic drift, beside the results on [effective population size](../../effective-population-size/README.md).

- [Effective sizes from diversity and selection need not match census size or determine fixation](effective-size-definitions-need-not-coincide.md)
- [A linear clock for coalescent effective size](linear-clock-criterion-for-coalescent-effective-size.md)
- [Equal pair clocks and different three-lineage laws in two Cannings models](equal-pair-clocks-and-different-three-lineage-laws.md)
- [Coalescent effective size and the variance of the offspring number](coalescent-effective-size-and-offspring-variance.md)
- [Waiting time for the coalescence of two lineages in a Cannings model](pair-coalescence-time-in-a-cannings-model.md)
- [Under fast migration the effective size is at most the census size](effective-size-under-fast-migration-is-at-most-the-census-size.md)
- [When Kimura's formula determines a fixation effective size](fixation-effective-size.md)
- [Harmonic-mean effective size of a sinusoidally varying population](harmonic-mean-size-of-a-sinusoidal-population.md)
- [Harmonic-mean clock for a periodic population](periodic-size-harmonic-mean-clock.md)
- [Neutral Wright–Fisher laws at cycle ends](neutral-diffusion-at-cycle-ends.md)

For the sinusoidal relative size $1+\varepsilon\sin(\omega t)$ with
$0\le\varepsilon<1$ and $\omega>0$, the long-run harmonic mean is
$\sqrt{1-\varepsilon^2}$. For any continuous positive periodic size,
substituting its harmonic mean preserves the joint law of the neutral
allele frequencies at cycle ends, but need not preserve their laws
within a cycle.

A single bottleneck is different. Suppose the continuous relative size is
positive, at most $1$ on $[0,T_0]$ and strictly below $1$ somewhere there,
then stays at $1$ after $T_0>0$. From an initial frequency strictly between
$0$ and $1$, no constant size matches the neutral diffusion's marginal laws
at both $T_0$ and $2T_0$.

In [discrete generations](../../effective-population-size/effective-size-under-fluctuating-population-size.md),
the harmonic mean is at most the geometric and arithmetic means and
approximates the inbreeding effective size with explicit error bounds.
For [random size fluctuations](../../effective-population-size/coalescent-effective-size-under-random-population-size-fluctuations.md),
the fast regime gives a stationary harmonic mean, whereas fluctuations on
the coalescent time scale can preclude a constant coalescent effective size.

## What the pair clock does not determine

The coalescent effective size $N_e=1/c_N$ of a Cannings model is read off from two lineages. It is defined for $c_N>0$, and then it is the mean time to their coalescence, which is finite; for $c_N=0$ they never coalesce. The genealogy of a larger sample, on the clock of $1/c_N$ generations, needs more.

- Under the [Möhle–Sagitov conditions](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/mohle-sagitov.md) it [converges to Kingman's coalescent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-chain-fdd.md) in finite dimensions.
- With highly skewed offspring numbers the limit can be [a coalescent with multiple mergers](../../../coalescent-theory/multiple-merger-coalescents/coalescent-limits-of-cannings-models/explicit-skew-offspring-models.md). Then $1/c_N$ is still a time scale, but there is no effective size in the sense of a [linear change of the Kingman clock](linear-clock-criterion-for-coalescent-effective-size.md).
- With migration on the coalescent time scale the limit is the [structured coalescent](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md), which keeps the demes of the lineages. It need not admit a single Kingman clock, that is, an effective size in this sense. With [fast migration](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/separation-of-time-scales-fast-migration-gives-k.md) the genealogy without the deme labels tends to Kingman's coalescent again.

## Sources

- P. Sjödin, I. Kaj, S. Krone, M. Lascoux and M. Nordborg, [*On the Meaning and Existence of an Effective Population Size*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1449138/), Genetics 169(2) (2005), 1061–1070, “The coalescent” (the two paragraphs defining and interpreting averaging), “Structured populations” (the comparison of migration and coalescence timescales) and “Discussion”, first paragraph.
- N. A. Rosenberg and M. Nordborg, Genealogical trees, coalescent theory and the analysis of genetic polymorphisms, Nat. Rev. Genet. 3 (2002), 380–390, p. 383. <https://doi.org/10.1038/nrg795> (not read; unverified).
- B. Eldon and J. Wakeley, Coalescent processes when the distribution of offspring number among individuals is highly skewed, Genetics 172 (2006), 2621–2633, Introduction and Discussion. <https://doi.org/10.1534/genetics.105.052175> (not read; unverified).
