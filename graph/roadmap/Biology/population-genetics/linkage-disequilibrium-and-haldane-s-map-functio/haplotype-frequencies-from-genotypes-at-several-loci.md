# Haplotype frequencies at several loci from genotype frequencies

Let $X$ be the set of haplotypes at $L\ge1$ loci, each with a finite set of alleles, so a haplotype is a sequence $x=(x_1,\dots,x_L)$ of alleles. The unphased genotype of a pair $(x,y)$ of haplotypes is the sequence of the unordered pairs $\{x_i,y_i\}$; write $xx$ for the genotype of $(x,x)$. For a probability vector $h$ on $X$ let

$$
G_h(g)=\sum_{(x,y)\text{ with genotype }g}h_xh_y
$$

be the genotype frequencies when the two haplotypes of an individual are independent draws from $h$.

1. For every haplotype $x$, $G_h(xx)=h_x^2$. So $h$ is determined by $G_h$.
2. There is a constant $c$, which depends only on the numbers of alleles at the loci, such that for all probability vectors $h$ and $h'$ on $X$

$$
\sum_{x\in X}|h_x-h'_x|\le c\sum_g|G_h(g)-G_{h'}(g)| .
$$

3. Let $N_x$ be the number of individuals with the genotype $xx$ in a sample of $n\ge1$ independent individuals with the genotype frequencies $G_h$, and let $\hat h_x=\sqrt{N_x/n}$. Then $\mathbb E\bigl[(\hat h_x-h_x)^2\bigr]\le(1-h_x^2)/n$ for every $x\in X$ and every $h$.
4. The independence of the two haplotypes is needed. At two loci with the alleles $A,a$ and $B,b$, a population in which every individual has the haplotypes $AB$ and $ab$ has the same genotype frequencies as one in which every individual has $Ab$ and $aB$, and the [linkage disequilibrium](linkage-diseq.md) is $\frac14$ in the first and $-\frac14$ in the second.

## Depends on

- [Linkage disequilibrium of a two-locus gamete law](linkage-diseq.md), for assertion 4

## Proof depends on

- [Bolzano–Weierstrass in a proper pseudometric space](../../../Analysis/sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md), for assertion 2
- [Variance of a binomial random variable](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md), for assertion 3

## Expansion

A good expansion finds an explicit constant in assertion 2 for two biallelic loci, and compares the estimate in assertion 3 with the maximum likelihood estimate.

## Related topics

- [Two-locus haplotype frequencies are identified by genotype frequencies](two-locus-haplotype-frequencies-are-identified-b.md): assertion 1 for two biallelic loci
- [Haplotype-frequency EM from unphased genotypes](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/haplotype-frequency-em-from-unphased-genotypes-a.md)

## Sources

- The statement and its proof are derived here.
