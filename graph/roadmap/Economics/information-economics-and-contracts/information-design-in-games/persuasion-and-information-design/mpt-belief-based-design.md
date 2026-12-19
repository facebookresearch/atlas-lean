# Mathevet–Perego–Taneva belief-based information design

Optimal information design in games splits into a private part, choosing the best common-knowledge component for each common belief, and a public part, concavifying that value at the prior.

**Setting.** Finitely many agents, a finite state set $\Theta$, a prior $\mu_0$, and a base game. Restrict to finite signal structures. A finitely supported distribution $e$ over states and belief hierarchies is consistent if it arises from a common-prior information structure; apply the decomposition and value formula on this domain. A consistent $e$ is minimal if no proper belief-closed subset of its support carries a consistent distribution. Let $\mathcal C^M$ be the minimal consistent distributions with finite support, and let $w(e)$ be the designer's payoff from $e$ under a fixed equilibrium selection.

**Theorem (Mathevet, Perego and Taneva 2020).** Every consistent distribution is a convex combination of minimal ones, and the designer's optimal value is

$$
V^*(\mu_0)=(\mathrm{cav}\,w^*)(\mu_0),\qquad w^*(\nu)=\sup\{w(e):e\in\mathcal C^M,\ \mathrm{marg}_\Theta e=\nu\},
$$

where $\mathrm{cav}$ denotes the concave closure on $\Delta(\Theta)$.

## Expansion

- Decompose a consistent distribution along its common-knowledge components, each a minimal consistent distribution.
- Show the mixture weights form a public signal whose induced common beliefs average to $\mu_0$.
- Optimize component by component, then concavify over common beliefs as in single-agent persuasion.

## Depends on

- [The value of persuasion is the concave closure at the prior](../../bayesian-persuasion/the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- Mathevet, L., Perego, J. and Taneva, I. (2020). On Information Design in Games. Journal of Political Economy 128, 1370–1404 (original article).
- [Mathevet, Perego and Taneva, On Information Design in Games, authors' manuscript](http://www.laurentmathevet.com/wp-content/uploads/2017/02/MPT.pdf)
