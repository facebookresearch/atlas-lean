# Optimal screening profit is continuous

How does the most that a principal can expect to collect by screening an agent depend on the distribution of the agent's type? This page looks at a screening environment with finitely many types and allocations. It asks how the optimal expected payment changes as the type distribution changes.

A *screening environment* $(\Theta, X, u)$ consists of compact metric spaces $\Theta$ (types) and $X$ (allocations) with their Borel σ-algebras and a jointly Lipschitz utility $u : X \times \Theta \to \mathbb{R}$, extended to $\Delta(X)$ by expectation as $Eu$. A *mechanism* is a pair $(x, t)$ with $x : \Theta \to \Delta(X)$ and measurable $t : \Theta \to \mathbb{R}$ satisfying (IC)

$$
Eu(x(\theta), \theta) - t(\theta) \ge Eu(x(\theta'), \theta) - t(\theta')
$$

for all $\theta, \theta'$ and (IR) $Eu(x(\theta), \theta) - t(\theta) \ge 0$ for all $\theta$. A *screening problem* adds a prior $\pi \in \Delta(\Theta)$, and a mechanism earns $\mathbb{E}_\pi[t(\theta)]$.

The *maximum expected payment* is the supremum of $\mathbb{E}_\pi[t(\theta)]$ over all mechanisms.

**Theorem.** For a screening environment $(\Theta, X, u)$ with $\Theta$ and $X$ finite, the maximum expected payment is a continuous function of $\pi \in \Delta(\Theta)$.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.2, with the proof in the Appendix.
