# Zhang-Zhou minimax rates of community detection

In stochastic block models with $K$ comparable communities, the minimax expected fraction of misclustered nodes decays exponentially, as $\exp(-(1+o(1))nI/2)$ for two communities and $\exp(-(1+o(1))nI/(\beta K))$ in general.

**Theorem (Zhang–Zhou).** For $n$ nodes, $K$ communities, $0<b<a<n$ and $\beta\ge1$, let $\Theta(n,K,a,b,\beta)$ be the set of stochastic block models whose community sizes lie in $[\frac{n}{\beta K},\frac{\beta n}{K}]$, whose within-community edge probabilities are at least $a/n$ and whose between-community edge probabilities are at most $b/n$. Let

$$
I=-2\log\Big(\sqrt{\tfrac an\cdot\tfrac bn}+\sqrt{\big(1-\tfrac an\big)\big(1-\tfrac bn\big)}\Big)
$$

be the Rényi divergence of order $1/2$ between $\operatorname{Ber}(a/n)$ and $\operatorname{Ber}(b/n)$, and let $r(\sigma,\hat\sigma)$ be the fraction of misclustered nodes after optimal relabeling. If $nI/(K\log K)\to\infty$ and $1\le\beta<5/3$, then

$$
\inf_{\hat\sigma}\sup_{\Theta(n,K,a,b,\beta)}\mathbb E\,r(\sigma,\hat\sigma)=\begin{cases}\exp\big(-(1+o(1))\,nI/2\big), & K=2,\\ \exp\big(-(1+o(1))\,nI/(\beta K)\big), & K\ge3.\end{cases}
$$

If instead $nI/K=O(1)$, then a constant fraction of nodes is misclustered in the minimax sense.

## Expansion

For the lower bound, reduce the global mis-match ratio to a local two-point testing problem for a single node, using exchangeability of the labels, and evaluate that test's optimal error via the Chernoff–Hellinger exponent of order $1/2$, which produces $I$. For the upper bound, analyze a penalized likelihood estimator by bounding, for each candidate labeling at a given distance from the truth, the probability that its likelihood exceeds that of the truth, then summing over labelings by a peeling argument.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [Exact recovery threshold for the two-community stochastic block model](exact-recovery-threshold-two-community-block-model.md)

## Sources

- A. Y. Zhang and H. H. Zhou, *Minimax rates of community detection in stochastic block models*, Annals of Statistics 44(5) (2016), Theorem 1.1. <https://doi.org/10.1214/15-AOS1428>
