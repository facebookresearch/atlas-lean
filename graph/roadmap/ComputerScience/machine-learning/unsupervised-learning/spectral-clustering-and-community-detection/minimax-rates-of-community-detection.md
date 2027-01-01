# Zhang-Zhou minimax rates of community detection

In stochastic block models with $K$ comparable communities, the minimax expected fraction of misclustered nodes decays exponentially in the parameter range below, as $\exp(-(1+o(1))nI/2)$ for two communities and $\exp(-(1+o(1))nI/(\beta K))$ for four or more. For three communities the constraint on their sizes gives the exponent $(1-\beta/3)nI/2$.

**Theorem (Zhang–Zhou).** Fix $\varepsilon>0$. For $n$ nodes, $K\ge2$ communities, $\varepsilon<b<a$ with $a/n<1-\varepsilon$, and a constant $\beta>1$ that does not depend on $n$, let $\Theta(n,K,a,b,\beta)$, assumed nonempty, be the set of stochastic block models whose community sizes lie in $[\frac{n}{\beta K},\frac{\beta n}{K}]$, whose within-community edge probabilities are at least $a/n$ and whose between-community edge probabilities are at most $b/n$. Let

$$
I=-2\log\Big(\sqrt{\tfrac an\cdot\tfrac bn}+\sqrt{\big(1-\tfrac an\big)\big(1-\tfrac bn\big)}\Big)
$$

be the Rényi divergence of order $1/2$ between $\operatorname{Ber}(a/n)$ and $\operatorname{Ber}(b/n)$, and let $r(\sigma,\hat\sigma)$ be the fraction of misclustered nodes after optimal relabeling. If $nI/(K\log K)\to\infty$ and $1<\beta<\sqrt{5/3}$ (the range of the cited theorem; larger $\beta$ are not claimed to fail; $\beta$ must stay away from $1$, because with exactly equal sizes, forced for instance by $K=2$ and $\beta=1+n^{-2}$, no node can change community alone), then

$$
\inf_{\hat\sigma}\sup_{\Theta(n,K,a,b,\beta)}\mathbb E\,r(\sigma,\hat\sigma)=\begin{cases}\exp\big(-(1+o(1))\,nI/2\big), & K=2,\\ \exp\big(-(1+o(1))\,(1-\beta/3)\,nI/2\big), & K=3,\\ \exp\big(-(1+o(1))\,nI/(\beta K)\big), & K\ge4.\end{cases}
$$

The case $K=3$ differs from the cited theorem, which has $nI/(\beta K)$ for all $K\ge3$. That exponent belongs to two communities that both have the least size $n/(\beta K)$. For $K=3$ and $1<\beta<2$ they cannot occur together, because the third community would have more than $\beta n/3$ nodes: any two communities have at least $(1-\beta/3)n$ nodes in total, and $(1-\beta/3)/2>1/(3\beta)$. The proof of this case is part of the Expansion.

If instead $nI/K$ stays bounded and $n/K\to\infty$, where $K\ge2$ may grow with $n$ (for fixed $K$ this means $nI=O(1)$), then the minimax expected fraction of misclustered nodes stays bounded away from $0$. Some condition of this kind is needed: for $K=n$ every community is a single node, and no node can be misclustered.

## Expansion

For the lower bound, reduce the global mis-match ratio to a local two-point testing problem for a single node, using exchangeability of the labels, and evaluate that test's optimal error via the Chernoff–Hellinger exponent of order $1/2$, which produces $I$. For the upper bound, analyze a penalized likelihood estimator by bounding, for each candidate labeling at a given distance from the truth, the probability that its likelihood exceeds that of the truth, then summing over labelings by a peeling argument.

For $K=3$, take the least favorable sizes that the constraint allows: about $\beta n/3$ nodes in the third community and equal sizes for the other two. The local test between these two, which have $(1-\beta/3)n$ nodes together, gives the lower bound. For the upper bound let a labeling differ from the truth in $m$ nodes after the best relabeling. A node that moves from community $u$ to community $v$ changes its status with all nodes of $u$ and $v$ that do not move, so at least $m\big((1-\beta/3)n-2m\big)$ pairs change, and each of them contributes a factor of at most $e^{-I/2}$ to the bound for the probability that this labeling has the larger likelihood. Sum over the at most $\binom nm2^m$ such labelings for $m=o(n)$; when $m$ is of order $n$, the number of changed pairs is of order $n^2$.

For the last statement, pair up communities of nearly equal size, keep half of each as known anchors, and encode independent bits by swapping one node of one community with one node of the other. A change of one bit changes the law of only $O(n/K)$ edges, so the two laws have an affinity bounded away from $0$, and a positive fraction of the bits is wrong on average. The anchors fix the labels at the cost of a constant factor in the loss.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [Exact recovery threshold for the two-community stochastic block model](exact-recovery-threshold-two-community-block-model.md)

## Sources

- A. Y. Zhang and H. H. Zhou, *Minimax rates of community detection in stochastic block models*, Annals of Statistics 44(5) (2016), Theorem 1.1. <https://doi.org/10.1214/15-AOS1428>
