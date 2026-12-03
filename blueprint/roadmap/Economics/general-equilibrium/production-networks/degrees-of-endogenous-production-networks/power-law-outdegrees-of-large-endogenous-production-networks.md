# Power-law outdegrees of large endogenous production networks

Under the hypotheses of [outdegrees of large endogenous production networks](outdegrees-of-large-endogenous-production-networks.md), suppose also that the average exogenous outdegrees follow a power law:

$$\bar\alpha_j = B\, j^{-\delta} h(j),$$

where:

- $\delta > 1$ and $B > 0$, with $\sum_{j \ge 1} \bar\alpha_j < 1$;
- $h$ is a positive function with $h(x)\, x^{\nu} \to \infty$ and $h(x)\, x^{-\nu} \to 0$ as $x \to \infty$, for every $\nu > 0$.

**Theorem.** Almost surely, for every $j$,

$$B\, j^{-\delta} h(j)\, \frac{e^{b_j}}{1 + e^{b_j}} \;\le\; \liminf_{n \to \infty} O_j(n) \;\le\; \limsup_{n \to \infty} O_j(n) \;\le\; B\, j^{-\delta} h(j).$$

**Proof.** The upper bound is part 2 of [indegree and outdegree bounds](indegree-and-outdegree-bounds-in-large-production-networks.md), and the lower bound is [outdegrees of large endogenous production networks](outdegrees-of-large-endogenous-production-networks.md), each with $\bar\alpha_j = B j^{-\delta} h(j)$. ∎

So the limiting outdegrees inherit the power law of the exponents, up to the factors $e^{b_j}/(1 + e^{b_j}) \in (0, 1)$.

## Depends on

- [Outdegrees of large endogenous production networks](outdegrees-of-large-endogenous-production-networks.md)

## Proof depends on

- [Indegree and outdegree bounds in large production networks](indegree-and-outdegree-bounds-in-large-production-networks.md)
- [Outdegrees of large endogenous production networks](outdegrees-of-large-endogenous-production-networks.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 6.2, Corollary 4, pp. 62–63.
