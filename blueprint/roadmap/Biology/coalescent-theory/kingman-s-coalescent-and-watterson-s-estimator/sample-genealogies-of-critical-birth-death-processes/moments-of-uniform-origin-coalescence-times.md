# Moments of coalescence times with a uniform origin prior

Fix $p>0$, integers $n\ge2$, $1\le k\le n-1$ and $1\le m\le k$. Use the [posterior origin mixture](posterior-law-of-critical-branching-origin.md) with $i=0$, the uniform prior on the positive time of origin. Let $T_{n,k}$ be the $k$-th largest of the sample's consecutive depths; the [random-origin finiteness criterion](finiteness-of-random-origin-coalescence-time-moments.md) applies.

**Proposition 2.9, uniform-prior moment formula (preprint).** The preprint recalls this formula from Gernhard, *New analytic results for speciation times in neutral models*, Corollary 2.2.

$$E^{(0)}_n\!\left(T_{n,k}^m\right)=\frac{\binom{n-k+m-1}{m}}{p^m\binom{k}{m}}.$$

All denominators are positive in the stated range.

## Depends on

- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- [Finiteness of random-origin coalescence-time moments](finiteness-of-random-origin-coalescence-time-moments.md)

## Proof depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)

## Expansion

Specialize the mixed order-statistic integral to $i=0$ and evaluate it with the beta integral. This is the source's explicit uniform-prior formula.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.

- T. Gernhard, *New analytic results for speciation times in neutral models*, *Bulletin of Mathematical Biology* 70(4) (2008), 1082–1097; credited by the preprint for this formula.
