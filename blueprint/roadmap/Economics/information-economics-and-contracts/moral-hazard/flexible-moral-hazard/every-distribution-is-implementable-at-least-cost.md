# Every distribution is implementable, and the cheapest contract is unique

In the [flexible moral hazard problem](flexible-moral-hazard-problem.md), assume the cost is smooth, and write $w^*_\mu = w_{\mu, m^*(\mu)}$ with $w_{\mu, m}$ and $m^*(\mu)$ as in [the first-order characterization](first-order-characterization-of-incentive-compatibility.md).

**Theorem.**

1. Every $\mu \in \mathcal{M}$ is $w^*_\mu$-IC; in particular every distribution is implementable.
2. If $\mu$ is $w$-IC for some $w \in \mathcal{W}$, then $w \ge w^*_\mu$ $\mu$-almost surely; so $w^*_\mu$ implements $\mu$ at least expected cost, and the cost-minimizing contract is unique $\mu$-almost everywhere.
3. If the cost is also monotone, then normalizing the derivative so that $\min_X c_\mu = 0$ gives $w^*_\mu(x) = u^{-1}(c_\mu(x))$, and $w^*_\mu$ is increasing on $X$.

Each output is paid exactly its marginal cost to the agent of shifting probability toward it, measured in utils; monotonicity of the cost makes this marginal cost, and hence the wage, increase with output.

## Depends on

- [Flexible moral hazard problem](flexible-moral-hazard-problem.md)
- [First-order characterization of incentive compatibility under flexible effort](first-order-characterization-of-incentive-compatibility.md)

## Proof depends on

- [First-order characterization of incentive compatibility under flexible effort](first-order-characterization-of-incentive-compatibility.md)
- [The derivative of a monotone cost of distributions is increasing](derivative-of-a-monotone-cost-is-increasing.md)

## Sources

- G. Georgiadis, D. Ravid and B. Szentes, "Flexible moral hazard problems", *Econometrica* 92(2) (2024), 387–409, <https://doi.org/10.3982/ecta21383>: Corollaries 1 and 2 with their proofs, and the remarks after Assumption 2 (normalization of $c_\mu$; under smoothness, monotonicity is equivalent to $c_\mu$ increasing). Read in the authors' accepted manuscript.
