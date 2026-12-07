# Finiteness of coalescence-time moments with a random origin

Fix $p>0$, integers $n\ge2$, $0\le i<n$, $1\le k\le n-1$, and a positive integer moment order $m$. Under the [posterior origin mixture](posterior-law-of-critical-branching-origin.md) $P^{(i)}_n$, let $T_{n,k}$ be the $k$-th largest of the consecutive depths of the sample genealogy.

**Proposition 2.9, finiteness criterion (preprint).**

$$E^{(i)}_n\!\left(T_{n,k}^m\right)<\infty\quad\Longleftrightarrow\quad m\le k+i.$$

This concerns a coalescence time, not the foundation time $T_{\mathrm{or}}$. The [uniform-origin formula](moments-of-uniform-origin-coalescence-times.md) treats the case $i=0$ separately.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)

## Expansion

Mix the fixed-origin order-statistic density against the posterior origin density. Its tail yields the positive-integer-moment threshold $m\le k+i$.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
