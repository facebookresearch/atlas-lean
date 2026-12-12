# Robust screening under small type perturbations

How much expected payment can a screening mechanism lose when the agent's types are moved by small amounts? This page compares a mechanism under one type distribution with a modified mechanism under a nearby distribution, where nearness is the notion of δ-closeness defined below.

In [joint screening with known marginals](joint-screening-with-known-marginals.md), a screening environment $(\Theta, X, u)$ has three parts. The first is a type space $\Theta$, a compact metric space with metric $d$ (for example a compact subset of $\mathbb{R}^K$ with the Euclidean metric). The second is an allocation space $X$, a compact metric space. The third is a continuous utility function $u : X \times \Theta \to \mathbb{R}$, where $u(x, \theta)$ is the value of allocation $x$ to an agent of type $\theta$. The agent has quasilinear utility $u(x, \theta) - t$ when paying $t$. A mechanism $(x, t)$ is a pair of measurable maps that assign to each type $\theta$ an allocation $x(\theta) \in X$ and a payment $t(\theta) \in \mathbb{R}$. It must be incentive compatible, $u(x(\theta), \theta) - t(\theta) \ge u(x(\theta'), \theta) - t(\theta')$ for all $\theta, \theta' \in \Theta$, and individually rational, $u(x(\theta), \theta) - t(\theta) \ge 0$ for all $\theta \in \Theta$. $\Delta(\Theta)$ is the set of Borel probability distributions on $\Theta$. For $\pi \in \Delta(\Theta)$, $\mathbb{E}_\pi[t] = \int t \, d\pi$ is the expected payment of $(x, t)$. Call $\pi, \pi' \in \Delta(\Theta)$ *$\delta$-close* if $\Theta$ can be partitioned into disjoint measurable sets $S_1, \dots, S_r$ such that $d(\theta, \theta') < \delta$ whenever $\theta, \theta'$ lie in the same $S_k$, and $\pi(S_k) = \pi'(S_k)$ for each $k$.

**Theorem.** For a fixed environment $(\Theta, X, u)$ and every $\epsilon > 0$ there is $\delta > 0$ such that for every mechanism $(x, t)$ there is a mechanism $(\tilde x, \tilde t)$ with $\tilde t(\theta') > t(\theta) - \epsilon$ whenever $d(\theta, \theta') < \delta$, and $\mathbb{E}_{\pi'}[\tilde t] > \mathbb{E}_\pi[t] - \epsilon$ whenever $\pi$ and $\pi'$ are $\delta$-close.

## Depends on

- [Joint screening with known marginals](joint-screening-with-known-marginals.md)

## Proof depends on

None.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 4.1, Lemma 4.3, due to Madarász and Prat (2012).
