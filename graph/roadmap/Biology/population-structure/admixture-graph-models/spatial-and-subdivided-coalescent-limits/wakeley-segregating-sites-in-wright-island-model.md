# Wakeley's distribution of segregating sites in Wright's island model with many demes

For a sample from one deme of the island model, with within-deme coalescence and migration on the $2N$-generation scale and many demes, a scattering phase with Ewens law of parameter $M$ is followed by a Kingman collecting phase.

Consider Wright's island model with $D$ demes of $N$ diploids and migration fraction $m$. Let $N \to \infty$ with $M = 4Nm \gt 0$ fixed and measure time in units of $2N$ generations, so that two lineages in the same deme coalesce at rate $1$ and each lineage migrates at rate $M/2$ to a uniformly chosen other deme; mutations occur at rate $\theta/2$ per lineage on the same scale. Sample $n$ genes from a single deme and then let $D \to \infty$.

**Theorem (Wakeley, 1998).** As $D \to \infty$, the number $K$ of lineages that leave the sampled deme before coalescing within it has the law of the number of alleles in the Ewens sampling formula with parameter $M$,

$$
P(K = k) = \frac{|s(n,k)|\,M^{k}}{M(M+1)\cdots(M+n-1)}, \qquad 1 \le k \le n,
$$

with $s(n,k)$ the Stirling numbers of the first kind, and these $K$ lineages, which occupy distinct demes with probability tending to one, have an ancestral partition converging to Kingman's coalescent with time measured in units of $D(1 + 1/M)$, that is, $2ND(1 + 1/M)$ generations. Given the genealogy, mutations on the two phases are independent Poisson; on the collecting phase their mean is $(\theta/2)D(1 + 1/M)$ times the total Kingman length of the $K$ lineages, which dominates as $D \to \infty$ on the event $K \ge 2$ (if $K = 1$ there is no collecting phase). The case $M = 0$ (an isolated deme) is excluded.

## Depends on

- [Scattering and collecting phases of the many-demes coalescent](../../../coalescent-theory/structured-coalescent/many-demes-scattering-collecting-phases.md)
- [Probability of a given number of alleles under the Ewens formula](../../../detecting-selection/ewens-watterson-test/num-alleles-prob.md)

## Proof depends on

- [Hoppe's urn generates the Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/hoppe-law-eq-ewens-prob.md)
- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The structured coalescent of the island model in the limit $N \to \infty$ with $M = 4Nm$ fixed.
2. The scattering phase as a race between coalescence at rate $\binom k2$ and emigration at rate $kM/2$, giving the Ewens law of the number of emigrant lineages.
3. The collecting phase for lineages in distinct demes, its Kingman limit on the time scale $D(1+1/M)$, and the resulting moments of the number of segregating sites.

## Sources

- [Wakeley, *Segregating Sites in Wright's Island Model*, Theoretical Population Biology (1998)](https://doi.org/10.1006/tpbi.1997.1355)
