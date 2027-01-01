# Exact recovery threshold for the two-community stochastic block model

For the symmetric two-community stochastic block model with logarithmic degrees, exact recovery is possible when $(\sqrt a-\sqrt b)^2>2$ and impossible when $(\sqrt a-\sqrt b)^2<2$; the case of equality is not covered here.

**Theorem (Abbe–Bandeira–Hall; Mossel–Neeman–Sly).** Let $n$ be even and let $G\sim\mathrm{SBM}(n,p,q)$ be a random graph on $n$ vertices split uniformly at random into two communities of size $n/2$, where vertex pairs are joined independently with probability $p=a\log n/n$ within a community and $q=b\log n/n$ across, with constants $a>b\ge0$. Say exact recovery is solvable if some estimator outputs the true partition (up to swapping the labels) with probability tending to one. Then:

1. if $(\sqrt a-\sqrt b)^2>2$, exact recovery is solvable, and the maximum likelihood estimator (minimum bisection) achieves it;
2. if $(\sqrt a-\sqrt b)^2<2$, exact recovery is not solvable: every estimator fails with probability bounded away from zero (indeed tending to one).

Equivalently, the threshold is $\frac{a+b}{2}-\sqrt{ab}=1$.

## Expansion

Upper bound: the maximum likelihood estimator is the minimum bisection, and it fails only if some balanced partition at distance $m\ge1$ swaps from the truth has at most as many cross edges; bound this probability for each $m$ by a sharp Chernoff estimate for the difference of two sums of Bernoulli variables and take a union bound over all balanced alternatives, which converges when $(\sqrt a-\sqrt b)^2>2$ (the dominant term is $m=1$: each of the order $n^2$ single swaps succeeds with probability at most $n^{-(\sqrt a-\sqrt b)^2+o(1)}$, giving total $n^{2-(\sqrt a-\sqrt b)^2+o(1)}\to0$). Lower bound: below the threshold, with high probability each community contains vertices with more neighbors in the other community than in their own (with isolated vertices handled separately when $b=0$); swapping one such vertex from each side gives a partition at least as likely as the truth, so no estimator succeeds with probability tending to one.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Sources

- E. Abbe, A. S. Bandeira and G. Hall, *Exact recovery in the stochastic block model*, IEEE Transactions on Information Theory 62(1) (2016), main threshold theorems. <https://doi.org/10.1109/TIT.2015.2490670>
- E. Mossel, J. Neeman and A. Sly, *Consistency thresholds for the planted bisection model*, Electronic Journal of Probability 21 (2016), threshold theorems. <https://doi.org/10.1214/16-EJP4185>
