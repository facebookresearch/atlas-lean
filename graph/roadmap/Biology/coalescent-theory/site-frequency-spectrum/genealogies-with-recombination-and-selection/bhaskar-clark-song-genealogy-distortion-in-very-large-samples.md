# Bhaskar-Clark-Song distortion of genealogical properties when the sample is very large

When the sample size is comparable to the square root of the population size, the discrete Wright-Fisher genealogy has many simultaneous mergers in its first generations, distorting rare-variant predictions of the coalescent.

Let $N \to \infty$ and let $n = n_N \le N$ be the sample size in the haploid discrete-time Wright-Fisher model of size $N$, in which each gene picks its parent uniformly from the previous generation. Let $A_1$ be the number of distinct parents of the $n$ sampled genes one generation back.

**Theorem (Bhaskar, Clark and Song, 2014).** The expected number of coalescences in the first generation is

$$
n - \mathbb E[A_1] = n - N\Bigl(1 - \bigl(1 - \tfrac1N\bigr)^{n}\Bigr) = \frac{n(n-1)}{2N} + O\Bigl(\frac{n^3}{N^2}\Bigr),
$$

so the first generation contains of order $n^2/N$ simultaneous mergers, which is unbounded when $n_N/\sqrt N \to \infty$. In this regime the discrete Wright-Fisher genealogy differs from Kingman's coalescent in its recent part, and the expected numbers of singletons and other rare variants predicted by the coalescent are distorted; the source quantifies these deviations for realistic human sample sizes.

## Depends on

- [Wright–Fisher transition probability of the lineage count](../../ancestral-lineage-counting-and-tavar-s-formula/wf-lineage-prob.md)
- [Finite-dimensional distributions of Kingman's coalescent](../../multiple-merger-coalescents/kingman-limit-of-cannings-models/kingman-fdd.md)

## Proof depends on

- [Tavaré's formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
- [Möhle–Sagitov: genealogies converge to Kingman's in finite dimensions](../../multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-chain-fdd.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The discrete Wright-Fisher genealogy of a large sample and its lineage-count transition probabilities.
2. Occupancy computations for the first generations and the count of simultaneous and multiple mergers.
3. Effect on expected rare-variant counts and comparison with Kingman's coalescent predictions.

## Sources

- [Bhaskar, Clark and Song, *Distortion of genealogical properties when the sample is very large*, Proceedings of the National Academy of Sciences (2014)](https://doi.org/10.1073/pnas.1322709111)
