# Mutation counts for a critical branching sample

Fix $p>0$, an integer $n\ge2$, and a mutation rate $\theta\ge0$. Consider the [fixed-origin law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$ for $t>0$, the [infinite-origin law](node-depth-law-with-infinite-time-of-origin.md) $P^{(\infty)}_n$, or a [posterior origin mixture](posterior-law-of-critical-branching-origin.md) $P^{(i)}_n$ for an integer $0\le i<n$.

**Definition (Section 3, preprint).** Under the [infinite-sites mutation model](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md), mutations occur along the lineages as independent Poisson processes of rate $\theta$. For $1\le k\le n-1$, let $\xi_k$ be the number of mutations carried by exactly $k$ sampled individuals. The [site frequency spectrum](../../site-frequency-spectrum/README.md) is the vector $(\xi_1,\ldots,\xi_{n-1})$. Define the [number of segregating sites](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/seg-sites.md) by

$$
S=\sum_{k=1}^{n-1}\xi_k.
$$

Write $E^t_n$, $E^{(\infty)}_n$ and $E^{(i)}_n$ for expectations under the corresponding genealogy laws with these mutation processes.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Node depths with an infinite time of origin](node-depth-law-with-infinite-time-of-origin.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- [Infinite-sites mutation on a finite genealogy](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)
- [Site frequency spectrum](../../site-frequency-spectrum/README.md)
- [Number of segregating sites](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/seg-sites.md)

## Sources

- C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>, Section 3. These locators and proposition numbers refer to this preprint.
