# Cornuet and Luikart's equilibrium null and heterozygosity-excess tests for recent bottlenecks

At mutation-drift equilibrium under infinite alleles, the expected gene diversity given the number of alleles does not depend on $\theta$, which provides the null against which a post-bottleneck heterozygosity excess is tested.

Consider a sample of $n \ge 2$ genes at a neutral locus in mutation-drift equilibrium under the infinite-alleles model with parameter $\theta \gt 0$, so that the allelic partition follows the Ewens sampling formula. Let $a_j$ be the number of alleles represented $j$ times, $K = \sum_ja_j$ the number of alleles, $H = \frac{n}{n-1}\bigl(1 - \sum_ja_jj^2/n^2\bigr)$ the sample gene diversity, and $|s(n,k)|$ the unsigned Stirling numbers of the first kind.

**Theorem (Cornuet and Luikart, 1996).** Given $K = k$, the allelic partition has the $\theta$-free law $P(a \mid K = k) = n!/(|s(n,k)|\prod_jj^{a_j}a_j!)$, so the equilibrium expectation $H_{\mathrm{eq}}(k) = \mathbb E_\theta[H \mid K = k]$ is the same for every $\theta \gt 0$:

$$
H_{\mathrm{eq}}(k) = \frac{1}{|s(n,k)|}\sum_{a:\ \sum_ja_j = k,\ \sum_jja_j = n}\frac{n!}{\prod_jj^{a_j}a_j!}\cdot\frac{n}{n-1}\Bigl(1 - \sum_j\frac{a_jj^2}{n^2}\Bigr).
$$

For $n = 2$ the diversity is a function of $K$ ($H = 0$ if $K = 1$, $H = 1$ if $K = 2$), so no excess can occur, and in general excess is defined against $H_{\mathrm{eq}}(K)$. The behavioural conclusions are regime-conditional findings of the source rather than theorems: in simulations of reductions in effective size, the number of alleles falls faster than gene diversity so that most loci show $H \gt H_{\mathrm{eq}}(K)$ for a limited number of generations; a sign test on the proportion of loci with excess and a test on standardised differences detect this, with power evaluated by simulation over sample sizes, numbers of loci, bottleneck sizes and times since the bottleneck, and with loci under the infinite-alleles model most useful.

## Depends on

- [Ewens sampling formula](../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Probability of a given number of alleles under the Ewens formula](../../detecting-selection/ewens-watterson-test/num-alleles-prob.md)

## Proof depends on

- [Ewens conditional probability given the number of alleles](../../detecting-selection/ewens-watterson-test/ewens-cond-prob.md)
- [Heterozygosity of a Wright–Fisher state](../../population-genetics/wright-fisher-markov-chain/heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Ewens sampling formula, the law of the number of alleles, and the conditional law of the partition given $K$.
2. The $\theta$-free conditional expectation of the gene diversity and its computation by enumeration or simulation.
3. Simulation of populations after a reduction in size, the two multilocus tests, and their type I and type II error rates under infinite-alleles and stepwise mutation.

## Sources

- [Cornuet and Luikart, *Description and Power Analysis of Two Tests for Detecting Recent Population Bottlenecks From Allele Frequency Data*, Genetics (1996)](https://doi.org/10.1093/genetics/144.4.2001)
