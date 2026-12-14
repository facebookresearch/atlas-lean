# Fixed-origin expected site frequency spectrum

Fix $p>0$, an integer $n\ge2$, a time of origin $t>0$, and a mutation rate $\theta\ge0$. Under the [fixed-origin sampling law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$, use the [mutation counts](mutation-counts-for-a-critical-branching-sample.md) $\xi_k$ and expectation $E^t_n$. Set $\tau=pt$.

**Proposition 3.1 (preprint).** For every integer $1\le k\le n-1$, the expected site frequency spectrum satisfies

$$
\begin{aligned}
E^t_n(\xi_k)=\frac{\theta}{p}\Bigg\{&
\frac{n-3k-1}{k}
+\frac{(n-k-1)(k+1)}{k\tau}\\
&+\frac{(1+\tau)^{k-1}}{\tau^{k+1}}
\Big[2\tau^2-2(n-2k-1)\tau-(n-k-1)(k+1)\Big]\\
&\qquad\cdot
\left[\ln(1+\tau)-\sum_{i=1}^{k-1}\frac{1}{i}
\left(\frac{\tau}{1+\tau}\right)^i\right]
\Bigg\}.
\end{aligned}
$$

For $k=1$, the sum from $i=1$ to $k-1$ is empty and equals $0$.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- [Infinite-sites mutation on a finite genealogy](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- Source mutation-length calculation for Proposition 3.1 and appendix integral evaluations, arXiv:1407.7720v1.

## Related results

- [Infinite expected counts with an infinite origin](infinite-origin-site-frequency-counts-have-infinite-expectation.md)
- [Old-origin limit of the normalized expected spectrum](old-origin-limit-of-the-normalized-expected-site-frequency-spectrum.md)
- [Expected spectrum with a uniform origin prior](uniform-origin-expected-site-frequency-spectrum.md)
- [Expected spectrum with a log-uniform origin prior](log-uniform-origin-expected-site-frequency-spectrum.md)

## Sources

- C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>, Section 3.2.1, Proposition 3.1. These locators and proposition numbers refer to this preprint.
