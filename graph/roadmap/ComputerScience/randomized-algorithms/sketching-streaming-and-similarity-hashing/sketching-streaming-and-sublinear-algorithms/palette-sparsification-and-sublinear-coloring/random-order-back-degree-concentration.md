# Concentration of the number of later-processed neighbors under a random order

Let $G$ be an $n$-vertex graph, let $\pi : V \to \{1, \dots, n\}$ be a uniformly random bijection, and let $\deg^{<}_\pi(v)$ be the number of neighbors $u$ of $v$ with $\pi(u) < \pi(v)$. For all sufficiently large $n$ and every vertex $v$ with $\pi(v) > 40 n\ln n/(\deg(v) + 1)$ (a condition on the random value $\pi(v)$),

$$
\Pr\Big[\deg^{<}_\pi(v) < \frac{\deg(v)\,\pi(v)}{2n} \;\Big|\; \pi(v)\Big] \le n^{-2.4}.
$$

## Proof sketch

Condition on $\pi(v) = i + 1$. The neighbors of $v$ preceding $v$ form a uniformly random subset of the other $n - 1$ vertices restricted to the first $i$ positions, so $\deg^{<}_\pi(v)$ is hypergeometric with parameters $N = n - 1$, $K = i$, $M = \deg(v)$ and mean $\deg(v)\,i/(n-1)$. The target threshold is at most about half the mean, and the hypergeometric lower tail $\exp(-t^2/(2\mu))$ with $t \approx \mu/2$ gives $\exp(-(1 - o(1))\mu/8)$; the hypothesis on $\pi(v)$ makes $\mu \ge (1 - o(1))\, 40\ln n \cdot \deg(v)/(\deg(v) + 1) \ge (1 - o(1))\, 20\ln n$, since $\deg(v) \ge 1$ whenever such a $\pi(v) \le n$ exists, hence the bound $n^{-2.5(1 - o(1))} \le n^{-2.4}$ for large $n$.

## Expansion

Proof prerequisites:

- [Hypergeometric distribution](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)

## Sources

- Sepehr Assadi, Helia Yazdanyar, "Simple Sublinear Algorithms for (Delta+1) Vertex Coloring via Asymmetric Palette Sparsification", SOSA (2025); TheoretiCS 5 (2026), Article 3, arXiv:2502.17629.
