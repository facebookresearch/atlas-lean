# Ironing by resampling does not lower welfare

If $A$ is a Bayesian $\beta$-approximation, so is the [ironed algorithm](ironing-an-allocation-rule-by-resampling.md) $\bar A$; in fact $\bar A$ has the same distribution of allocations, hence the same expected cost, and $\mathbb E[v_i \bar x_i(v_i)] \ge \mathbb E[v_i x_i(v_i)]$ for every agent.

## Proof sketch

Changing variables to quantiles and integrating by parts gives

$$
\mathbb E[v_i x_i(v_i)] = \int_0^1 \big( G_i(1) - G_i(F_i(z)) \big)\, dz,
$$

and similarly for $\bar G_i$; since $\bar G_i(1) = G_i(1)$ and $\bar G_i \le G_i$, the ironed welfare is at least the original.

## Depends on

- [Ironing an allocation rule by resampling](ironing-an-allocation-rule-by-resampling.md)
- [Bayesian single-parameter algorithm design](bayesian-single-parameter-algorithm-design.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Section 3.2, Lemma 3.4 and its proof (p. 305).
