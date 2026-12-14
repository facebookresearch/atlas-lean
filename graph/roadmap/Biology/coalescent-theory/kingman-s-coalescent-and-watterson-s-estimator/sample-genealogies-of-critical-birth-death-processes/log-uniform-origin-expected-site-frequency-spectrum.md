# Log-uniform-origin expected site frequency spectrum

Fix $p>0$, an integer $n\ge2$, and a mutation rate $\theta\ge0$. Use the [posterior origin mixture](posterior-law-of-critical-branching-origin.md) $P^{(1)}_n$ associated with the log-uniform prior density $g_1(t)=t^{-1}$ on $(0,\infty)$, and the [mutation counts](mutation-counts-for-a-critical-branching-sample.md) $\xi_k$. Write $E^{(1)}_n$ for expectation under this mixture with the mutation processes. For each integer $m\ge0$, define the harmonic number $\mathcal H_m=\sum_{j=1}^m j^{-1}$, with $\mathcal H_0=0$ for the empty sum.

**Proposition 3.5 (preprint).** For every integer $1\le k\le n-3$,

$$
E^{(1)}_n(\xi_k)=
\frac{\theta}{p}\frac{n(n-1)}{(n-k)(n-k-2)}
\left[
\frac{n+k-2}{k}
-\frac{2(n-1)}{n-k-1}
\big(\mathcal H_{n-1}-\mathcal H_k\big)
\right].
$$

For $n=2$ or $n=3$, the stated range of $k$ is empty. The formula makes no assertion for the frequency classes $k=n-2$ or $k=n-1$.

## Depends on

- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- [Infinite-sites mutation on a finite genealogy](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- Source posterior-mixture mutation calculation for Proposition 3.5 and appendix integral evaluations, arXiv:1407.7720v1.

## Sources

- C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>, Section 3.2.3, Proposition 3.5. These locators and proposition numbers refer to this preprint.
