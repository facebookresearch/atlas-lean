# Joint screening with known marginals

A *screening environment* $(\Theta, X, u)$ consists of compact metric spaces $\Theta$ (types) and $X$ (allocations) with their Borel σ-algebras and a jointly Lipschitz utility $u : X \times \Theta \to \mathbb{R}$, extended to $\Delta(X)$ by expectation as $Eu$. A *mechanism* is a pair $(x, t)$ with $x : \Theta \to \Delta(X)$ and measurable $t : \Theta \to \mathbb{R}$ satisfying (IC)

$$
Eu(x(\theta), \theta) - t(\theta) \ge Eu(x(\theta'), \theta) - t(\theta')
$$

for all $\theta, \theta'$ and (IR) $Eu(x(\theta), \theta) - t(\theta) \ge 0$ for all $\theta$. A *screening problem* adds a prior $\pi \in \Delta(\Theta)$, and a mechanism earns $\mathbb{E}_\pi[t(\theta)]$.

Given screening problems $(\Theta^g, X^g, u^g, \pi^g)$ for $g = 1, \dots, G$, the *joint environment* has $\Theta = \prod_g \Theta^g$, $X = \prod_g X^g$ and $u(x, \theta) = \sum_g u^g(x^g, \theta^g)$; its mechanisms take $x : \Theta \to \prod_g \Delta(X^g)$ and measurable $t$, with (IC) and (IR) as above. Let $\Pi$ be the set of $\pi \in \Delta(\Theta)$ with marginal $\pi^g$ on each $\Theta^g$; the *joint screening problem* evaluates a mechanism by $\inf_{\pi \in \Pi}\mathbb{E}_\pi[t(\theta)]$. Let $R^{\ast g}$ be the supremum of expected payment in the problem $(\Theta^g, X^g, u^g, \pi^g)$ and $R^\ast = \sum_g R^{\ast g}$.

If $(x^{\ast g}, t^{\ast g})$ is a mechanism for component $g$ for each $g$, then the *separate-screening mechanism* $x^\ast(\theta) = (x^{\ast 1}(\theta^1), \dots, x^{\ast G}(\theta^G))$, $t^\ast(\theta) = \sum_g t^{\ast g}(\theta^g)$ is a mechanism of the joint environment, and $\mathbb{E}_\pi[t^\ast] = \sum_g \mathbb{E}_{\pi^g}[t^{\ast g}]$ for every $\pi \in \Pi$; in particular, if each $(x^{\ast g}, t^{\ast g})$ is optimal, it earns $R^\ast$ under every $\pi \in \Pi$.

## Proof

The joint (IC) and (IR) inequalities are the sums over $g$ of the component inequalities, by additive separability of $u$. The expected payment is a sum of functions of single components, whose expectations under $\pi \in \Pi$ depend only on the marginals.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the argument is self-contained.

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 2.1 (screening problems) and Section 2.2 (joint screening and the separate-screening mechanism). The source notes that optimal mechanisms exist in each component problem, citing Balder (1996), and that its main result holds with $R^\ast$ defined through suprema.
