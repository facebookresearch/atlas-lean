# Large-sample limit of critical branching sample genealogies

Use the ordered depths of the [fixed-origin sampling construction](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) and its [infinite-origin law](node-depth-law-with-infinite-time-of-origin.md) and [posterior origin laws](posterior-law-of-critical-branching-origin.md) to define the coalescent point process $\pi_n = \sum_{k=1}^{n-1}\delta_{(k/n, H_k)}$ of a sample of size $n$ from a critical birth–death tree, with sampling parameter tied to the sample size by $p = n/\alpha$ for a fixed $\alpha > 0$, so that, before conditioning on sample size, at fixed positive origin time and conditional on population survival, the expected number of sampled individuals is of order $n$. For each $n$, choose $N_n>p=n/\alpha$; the sampling construction is then admissible. In the prior-$i$ assertions, $i\ge0$ is fixed and $n>i$ is understood. View the point measures on $[0,1]\times(0,\infty]$, with zero mass at horizontal endpoints and depth $+\infty$, and use its vague topology. This retains the boundary and tail counts needed to order the largest depths. Let $\pi$ be the Poisson point measure on $(0,1)\times(0,\infty)$ with intensity $\alpha\, dl\, x^{-2}\, dx$, let $(\rho_j)_{j\ge0}$ be independent exponential variables of rate $\alpha$ (mean $1/\alpha$), and set $e_i=(\rho_0+\cdots+\rho_i)^{-1}$ for $i\ge0$. Each $e_i$ has the inverse-gamma law with shape $i+1$ and scale $\alpha$, with density

$$t \mapsto \frac{\alpha^{i+1} e^{-\alpha/t}}{i!\, t^{i+2}}\, \mathbf 1_{t>0}.$$

**Fixed-origin limit (preprint, Lemma 4.8, citing Popović, Theorem 5).** For fixed $t>0$, under $P^t_n$, $\pi_n$ converges in law to the Poisson point measure with intensity $\alpha\,dl\,x^{-2}\,dx$ restricted to $(0,1)\times(0,t)$.

**Theorem 4.1 (preprint).** The preprint generalizes the uniform-prior result of Aldous–Popovic, Corollary 2. As $n \to \infty$:

1. under $P^{(\infty)}_n$, $\pi_n$ converges in law to $\pi$;
2. for every $i \ge 0$, under $P^{(i)}_n$ the pair $(\pi_n, T_{\mathrm{or}})$ converges in law to a pair $(\pi^{(i)}, T^{(i)}_{\mathrm{or}})$, where $T^{(i)}_{\mathrm{or}}$ has the law of $e_i$ and, given the origin time, $\pi^{(i)}$ is a Poisson point measure with the intensity of $\pi$ truncated to depths below the origin.

**Theorem 4.4 (preprint).** For every $i \ge 0$, $\pi^{(i)}$ has the law of $\pi$ with its $i+1$ largest atoms removed. In particular, for $i\ge1$, it has the law of $\pi^{(i-1)}$ with its largest atom removed.

**Corollary 4.2 and Proposition 4.3 (preprint).** Fix an integer $k\ge1$; prelimit order statistics are considered for $n\ge k+1$. Let $T_1>T_2>\cdots$ be the decreasing depths of the atoms of $\pi$, and let $T^{(i)}_1>T^{(i)}_2>\cdots$ be those of $\pi^{(i)}$. The depths of the largest atoms of $\pi$ satisfy $(T_1,\dots,T_k) \overset{d}{=} (e_0,\dots,e_{k-1})$, where the $e_j$ use the jointly defined exponential sequence above. For every $i\ge0$, $(T^{(i)}_{\mathrm{or}},T^{(i)}_1,\ldots,T^{(i)}_k)$ has the joint law $(e_i,e_{i+1},\ldots,e_{i+k})$. Under $P^{(\infty)}_n$, the $k$ oldest coalescence times converge jointly to $(e_0,\ldots,e_{k-1})$; under $P^{(i)}_n$ the origin time and the $k$ oldest coalescence times converge jointly to $(e_i, e_{i+1},\dots,e_{i+k})$.

**Proposition (Proposition 4.5).** For mutation rate $\theta\ge0$, fixed $t > 0$, $i \in \{0,1\}$ and integer $k \ge 1$,

$$\lim_{n\to\infty} E^t_n(\xi_k) = \frac{\alpha\theta}{k}, \qquad \lim_{n\to\infty} E^{(i)}_n(\xi_k) = \frac{\alpha\theta}{k},$$

where $\xi_k$ is the number of mutations (rate $\theta$) carried by $k$ sampled individuals.

So in the large-sample limit, the genealogy with prior $x^{-i}$ on the origin is the scale-invariant Poisson genealogy with the $i+1$ oldest splits removed, and the origin time is the depth of the last removed split.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Node depths with an infinite time of origin](node-depth-law-with-infinite-time-of-origin.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- [Fixed-origin expected site frequency spectrum](fixed-origin-expected-site-frequency-spectrum.md)
- [Uniform-origin expected site frequency spectrum](uniform-origin-expected-site-frequency-spectrum.md)
- [Log-uniform-origin expected site frequency spectrum](log-uniform-origin-expected-site-frequency-spectrum.md)

## Proof depends on

- [Node depths with an infinite time of origin](node-depth-law-with-infinite-time-of-origin.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)
- [Mutation counts for a critical branching sample](mutation-counts-for-a-critical-branching-sample.md)
- [Fixed-origin expected site frequency spectrum](fixed-origin-expected-site-frequency-spectrum.md)
- [Uniform-origin expected site frequency spectrum](uniform-origin-expected-site-frequency-spectrum.md)
- [Log-uniform-origin expected site frequency spectrum](log-uniform-origin-expected-site-frequency-spectrum.md)

## Expansion

An expansion separates the point-measure convergence, the joint order-statistic laws, the largest-atom removal law, and the spectrum limits into atomic results.

Under $P^{(\infty)}_n$, with $p = n/\alpha$, each $H_k$ satisfies $P(H_k > x) = 1/(1+nx/\alpha) \approx \alpha/(nx)$, so among the $n-1$ i.i.d. depths placed at spacing $1/n$ the number exceeding $x$ in a horizontal window of length $l$ is approximately Poisson with mean $l\alpha/x$, which is the intensity $\alpha\, dl\, x^{-2} dx$. The map $x \mapsto 1/x$ sends the depths of $\pi$ to a homogeneous Poisson process of rate $\alpha$ on $(0,\infty)$, so the ordered largest depths are reciprocals of partial sums of exponentials, the inverse-gamma laws $e_j$. Conditioning a critical tree on its origin with prior $x^{-i}$ is, in the limit, the same as declaring the $(i+1)$-th oldest split to be the origin, which explains Theorem 4.4.

## Source convention

The conditional cutoff is the origin time itself: at fixed origin $t$, every finite-sample depth is bounded by $t$, so the limiting point measure has no atom above $t$. The factor $\alpha$ in the cutoff $(0,\alpha t)$ in the preprint's definition of $\pi^t$ is inconsistent with that bound and with the joint largest-depth law. The conditional intensity used here is $\alpha\,dl\,x^{-2}\,dx$ on $(0,1)\times(0,t)$. The source's ambient compact-set formulation includes the zero-depth boundary, where the intensity is not locally finite. The space $[0,1]\times(0,\infty]$ used here excludes that boundary while retaining relatively compact sets bounded away from zero, including depth tails and horizontal endpoints. All measures put zero mass on the added endpoints. The preprint's exponential parameter $1/\alpha$ is a scale (mean); its density calculation corresponds to rate $\alpha$.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.

- D. Aldous and L. Popovic, *A critical branching process model for biodiversity*, *Advances in Applied Probability* 37(4) (2005), 1094–1115; cited by the preprint for the uniform-prior limit.
