# Stationary relational contracts are limited by dynamic enforcement

In [relational contracts](relational-contracts-between-a-principal-and-an-agent.md), an effort schedule $e : \Theta \to \mathcal E$ with expected surplus

$$
s = \mathbb{E}_\theta[\mathbb{E}_y[y \mid e(\theta)] - c(e(\theta), \theta)]
$$

can be implemented by a stationary contract if and only if there is a payment schedule $W : \Phi \to \mathbb{R}$ with

- (IC)

    $$
    e(\theta) \in \arg\max_e \mathbb{E}_y[W(\varphi) \mid e] - c(e, \theta)
    $$

    for all $\theta \in \Theta$, and

- (DE)

    $$
    \dfrac{\delta}{1 - \delta}(s - \bar s) \ge \sup_\varphi W(\varphi) - \inf_\varphi W(\varphi).
    $$

## Depends on

- [Stationary relational contracts are optimal](stationary-relational-contracts-are-optimal.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section III, Theorem 3, with the proof in the Appendix. The source's proof combines the principal's and the agent's no-reneging constraints under reversion to the outside options.
