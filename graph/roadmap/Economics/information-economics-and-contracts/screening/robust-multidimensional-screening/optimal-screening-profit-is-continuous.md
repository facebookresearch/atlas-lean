# Optimal screening profit is continuous

How does the most that a principal can expect to collect by screening an agent depend on the distribution of the agent's type? This page looks at a screening environment with finitely many types and allocations. It asks how the optimal expected payment changes as the type distribution changes.

In [joint screening with known marginals](joint-screening-with-known-marginals.md), a screening environment $(\Theta, X, u)$ has three parts: a set $\Theta$ of agent types, a set $X$ of allocations, and a utility function $u$. Here $u(x, \theta)$ is the value of allocation $x$ to an agent of type $\theta$. The agent has quasilinear utility $u(x, \theta) - t$ when paying $t$. A mechanism $(x, t)$ assigns to each type $\theta$ an allocation $x(\theta) \in X$ and a payment $t(\theta) \in \mathbb{R}$. It must be incentive compatible, $u(x(\theta), \theta) - t(\theta) \ge u(x(\theta'), \theta) - t(\theta')$ for all $\theta, \theta' \in \Theta$, and individually rational, $u(x(\theta), \theta) - t(\theta) \ge 0$ for all $\theta \in \Theta$. $\Delta(\Theta)$ is the set of probability distributions on $\Theta$. For $\pi \in \Delta(\Theta)$, the expected payment of $(x, t)$ is $\mathbb{E}_\pi[t]$. The maximum expected payment is the supremum of $\mathbb{E}_\pi[t]$ over all mechanisms $(x, t)$.

**Theorem.** For a screening environment $(\Theta, X, u)$ with $\Theta$ and $X$ finite, the maximum expected payment is a continuous function of $\pi \in \Delta(\Theta)$.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.2, with the proof in the Appendix.
