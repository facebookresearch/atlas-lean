# Bateman-Mukai bounds from mutation-accumulation experiments

From the per-generation decline in mean and increase in among-line variance in mutation-accumulation lines, the genomic mutation rate is at least $\Delta M^2/\Delta V$ and the absolute mean effect at most $\Delta V/|\Delta M|$.

Let mutations accumulate in replicate inbred lines as a Poisson process with rate $U>0$ per genome per generation, with independent effects $a$ having finite mean $\mathbb{E}a\ne0$ and second moment $\mathbb{E}a^2>0$, so $\Delta M=U\,\mathbb{E}a$ and $\Delta V=U\,\mathbb{E}a^2$.

**Theorem (Bateman; Mukai, 1964).** Under the hypotheses above

$$
U\ge\frac{(\Delta M)^2}{\Delta V},\qquad |\mathbb{E}a|\le\frac{\Delta V}{|\Delta M|},
$$

Equality holds in both if and only if the mutational effect is almost surely constant.

## Depends on

None.

## Proof depends on

- [Additive genetic variance](../../fisher-s-decomposition-of-genetic-variance/add-var.md)
- [Neutral drift of the mean of an additive trait under the infinitesimal model](../../mendelian-segregation-and-the-infinitesimal-mode/neutral-drift-of-a-quantitative-trait-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Poisson accumulation of mutations in inbred lines.
2. Mean and variance changes as moments of the effect distribution.
3. Jensen/Cauchy-Schwarz bounds and the equality case.

## Sources

- [T. Mukai, *The genetic structure of natural populations of Drosophila melanogaster. I. Spontaneous mutation rate of polygenes controlling viability*, Genetics 50 (1964), 1-19](https://doi.org/10.1093/genetics/50.1.1)
