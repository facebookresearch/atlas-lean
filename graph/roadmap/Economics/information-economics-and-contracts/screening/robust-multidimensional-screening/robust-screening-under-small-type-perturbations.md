# Robust screening under small type perturbations

How much expected payment can a screening mechanism lose when the agent's types are moved by small amounts? This page compares a mechanism under one type distribution with a modified mechanism under a nearby distribution, where nearness is the notion of δ-closeness defined below.

A *screening environment* $(\Theta, X, u)$ consists of compact metric spaces $\Theta$ (types) and $X$ (allocations) with their Borel σ-algebras and a jointly Lipschitz utility $u : X \times \Theta \to \mathbb{R}$, extended to $\Delta(X)$ by expectation as $Eu$. A *mechanism* is a pair $(x, t)$ with $x : \Theta \to \Delta(X)$ and measurable $t : \Theta \to \mathbb{R}$ satisfying (IC)

$$
Eu(x(\theta), \theta) - t(\theta) \ge Eu(x(\theta'), \theta) - t(\theta')
$$

for all $\theta, \theta'$ and (IR) $Eu(x(\theta), \theta) - t(\theta) \ge 0$ for all $\theta$. A *screening problem* adds a prior $\pi \in \Delta(\Theta)$, and a mechanism earns $\mathbb{E}_\pi[t(\theta)]$.

Here $d$ is the metric of $\Theta$.

Call $\pi, \pi' \in \Delta(\Theta)$ *$\delta$-close* if $\Theta$ can be partitioned into disjoint measurable sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta, \theta'$ lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$.

**Theorem.** For a fixed environment $(\Theta, X, u)$ and every $\epsilon > 0$ there is $\delta > 0$ such that for every mechanism $(x, t)$ there is a mechanism $(\tilde x, \tilde t)$ with $\tilde t(\theta') > t(\theta) - \epsilon$ whenever $d(\theta, \theta') < \delta$, and $\mathbb{E}_{\pi'}[\tilde t] > \mathbb{E}_\pi[t] - \epsilon$ whenever $\pi$ and $\pi'$ are $\delta$-close.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.3, due to Madarász and Prat (2012).
