# Expected site frequency spectrum of a critical branching sample

Fix $p>0$ and an integer $n\ge2$. Use the [fixed-origin law](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md) $P^t_n$, the [infinite-origin law](node-depth-law-with-infinite-time-of-origin.md) $P^{(\infty)}_n$, and the [posterior origin mixtures](posterior-law-of-critical-branching-origin.md) $P^{(i)}_n$ for $0\le i<n$. Mutations are independent Poisson processes of rate $\theta\ge0$ along the lineages, under the infinite-sites model. Let $\xi_k$ count mutations carried by exactly $k$ sampled individuals, for $1\le k\le n-1$, and set $S=\sum_{k=1}^{n-1}\xi_k$. The infinite-expectation and normalized-limit assertions below require $\theta>0$.

**Proposition (fixed origin; Proposition 3.1, preprint).** For $1 \le k \le n-1$, $t > 0$ and $\tau = pt$,

$$E^t_n(\xi_k) = \frac{\theta}{p} \left\{ \frac{n-3k-1}{k} + \frac{(n-k-1)(k+1)}{k\tau} + \frac{(1+\tau)^{k-1}}{\tau^{k+1}} \Big[ 2\tau^2 - 2(n-2k-1)\tau - (n-k-1)(k+1) \Big] \Big[ \ln(1+\tau) - \sum_{i=1}^{k-1} \frac{1}{i}\Big(\frac{\tau}{1+\tau}\Big)^{i} \Big] \right\}.$$

**Proposition (Propositions 3.2 and 3.3).** For $\theta>0$ and $1\le k\le n-1$, under $P^{(\infty)}_n$ every $\xi_k$ has infinite expectation, but the normalized spectrum is flat in the limit of an old origin:

$$\lim_{t\to\infty} \frac{E^t_n(\xi_k)}{E^t_n(S)} = \frac{1}{n-1}.$$

**Proposition (uniform prior; Proposition 3.4).** For $1 \le k \le n-1$,

$$E^{(0)}_n(\xi_k) = \frac{n\,\theta}{p\,k}.$$

**Proposition (prior $1/x$; Proposition 3.5).** For $1 \le k \le n-3$, with $\mathcal H_k = \sum_{j=1}^k j^{-1}$,

$$E^{(1)}_n(\xi_k) = \frac{\theta}{p}\cdot\frac{n(n-1)}{(n-k)(n-k-2)} \left[ \frac{n+k-2}{k} - \frac{2(n-1)}{n-k-1}\big(\mathcal H_{n-1} - \mathcal H_k\big) \right].$$

For $\theta>0$, under the uniform prior the expected spectrum is proportional to $1/k$, the same shape as the neutral spectrum under Kingman's coalescent, even though the genealogy is that of a critical branching population rather than a constant-size one.

## Depends on

- [Fixed-origin sample genealogy](coalescent-point-process-of-a-sample-from-a-critical-birth-death-tree.md)
- [Node depths with an infinite time of origin](node-depth-law-with-infinite-time-of-origin.md)
- [Posterior law of the time of origin](posterior-law-of-critical-branching-origin.md)

## Proof depends on

- [Finiteness of infinite-origin coalescence-time moments](finiteness-of-infinite-origin-coalescence-time-moments.md)
- [Moments with a uniform origin prior](moments-of-uniform-origin-coalescence-times.md)

## Expansion

An expansion separates the fixed-origin formula, the two infinite-origin assertions, and the uniform/log-uniform formulas into atomic result pages. The source proof uses the following constructions.

Label sampled individuals $0,\ldots,n-1$, and let $H_j$ be the depth between individuals $j-1$ and $j$ for $1\le j\le n-1$. Set $H_0=H_n=T_{\mathrm{or}}$, where the origin is $t$ for the fixed-origin law, $+\infty$ for the infinite-origin law, and random under the prior mixture; set $\max\varnothing=0$. For $1\le k\le n-1$ and $0\le j\le n-k$, a mutation on the branch above individual $j$ at height $\ell$ is carried by exactly the individuals $j, j+1, \dots, j+k-1$ if and only if $\max(H_{j+1},\dots,H_{j+k-1}) < \ell < \min(H_j, H_{j+k})$, with those boundary conventions. For fixed origin $t$, the node depths are i.i.d., so $E(\xi_k)$ reduces to $\theta$ times an expected length expressed through one-dimensional integrals of powers of the distribution function $F(x) = \frac{(1+pt)\,px}{pt\,(1+px)}$; here $0\le x\le t$, with $F(x)=0$ below $0$ and $F(x)=1$ above $t$. These are integrals of the form $\int x^{k-l}(1+x)^{-k}dx$, evaluated in closed form in the appendix. Mixing over the posterior of the origin time gives the formulas for $P^{(0)}_n$ and $P^{(1)}_n$, while for infinite origin the largest coalescence time has infinite expectation. Its exchangeable position and the source mutation calculation give infinite expected counts in each nontrivial frequency class when $\theta>0$.

## Source convention

For $\theta=0$ there are no mutations, so all $\xi_k$ and $S$ are zero; the normalized ratio is not asserted in that case.

The log-uniform formula is asserted only through $k=n-3$. The references to unshown cases in the preprint's Remark 3.6 contain an index inconsistency: Proposition 3.5 already gives $k=n-3$ (for example, $n=4,k=1$ gives $2\theta/p$). The remaining endpoint classes $k=n-2,n-1$ are outside the displayed formula.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
