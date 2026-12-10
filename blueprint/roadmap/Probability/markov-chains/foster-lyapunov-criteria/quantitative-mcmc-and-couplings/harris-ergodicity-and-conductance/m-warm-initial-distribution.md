# M-warm initial distribution

This page defines when the initial distribution of a Markov chain is $M$-warm with respect to the chain's invariant probability measure. Conductance mixing bounds on continuous or unbounded state spaces place this condition on the starting law.

Let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ with invariant probability measure $\pi$. For a probability measure $\mu_0$ on $(\mathcal{X}, \mathcal{B})$, $\mu_0 \ll \pi$ means that $\mu_0$ is absolutely continuous with respect to $\pi$, that is, $\pi(A) = 0$ implies $\mu_0(A) = 0$ for every $A \in \mathcal{B}$. In that case, $d\mu_0 / d\pi$ denotes the Radon–Nikodym density of $\mu_0$ with respect to $\pi$, and $\|f\|_{L^\infty(\pi)}$ denotes the $\pi$-essential supremum of $|f|$.

**Definition.** An initial probability measure $\mu_0$ on $(\mathcal{X}, \mathcal{B})$ is **$M$-warm** with respect to $\pi$ (for a constant $M \ge 1$) if $\mu_0(A) \le M \, \pi(A)$ for every $A \in \mathcal{B}$ (equivalently, $\mu_0 \ll \pi$ and $\|d\mu_0 / d\pi\|_{L^\infty(\pi)} \le M$).

## Depends on

- [Markov chain construction theorem](../../../construction-of-markov-chains/markov-chain-construction.md)

## Proof depends on

None.

## Sources

- L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*, Random Structures & Algorithms 4(4) (1993), 359–412, §1, [DOI:10.1002/rsa.3240040402](https://doi.org/10.1002/rsa.3240040402).
