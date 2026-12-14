# Old-origin limit of the normalized expected site frequency spectrum

Fix $p>0$, an integer $n\ge2$, and a mutation rate $\theta>0$. For each time of origin $t>0$, use the [fixed-origin sampling law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$, the [mutation counts](mutation-counts-for-a-critical-branching-sample.md) $\xi_k$, and the [number of segregating sites](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/seg-sites.md) $S=\sum_{j=1}^{n-1}\xi_j$. Write $E^t_n$ for expectation under this law with the mutation processes.

**Proposition 3.3 (preprint).** For every integer $1\le k\le n-1$,

$$
\lim_{t\to\infty}\frac{E^t_n(\xi_k)}{E^t_n(S)}=\frac{1}{n-1}.
$$

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- [Infinite-sites mutation on a finite genealogy](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)
- [Number of segregating sites](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/seg-sites.md)

## Proof depends on

- [Fixed-origin expected site frequency spectrum](fixed-origin-expected-site-frequency-spectrum.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- Source limit of Proposition 3.1 used to prove Proposition 3.3, arXiv:1407.7720v1, Section 3.2.2.

## Sources

- C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>, Section 3.2.2, Proposition 3.3. These locators and proposition numbers refer to this preprint.
