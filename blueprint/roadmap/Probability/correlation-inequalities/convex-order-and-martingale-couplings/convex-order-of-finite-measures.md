# Convex order and martingale transport plans for finite measures

Let $\mathcal M$ be the set of finite Borel measures $\mu$ on $\mathbb R$ with finite first moment, $\int |x|\,d\mu(x) < \infty$. For $\mu \in \mathcal M$ with mass $\mu(\mathbb R) > 0$, its *barycenter* is $\mu(\mathbb R)^{-1} \int x\,d\mu(x)$, and its *quantile function* is $G_\mu(s) = \inf\{x : \mu(]-\infty, x]) \ge s\}$ for $s \in\, ]0, \mu(\mathbb R)]$, so that $\mu$ is the image of Lebesgue measure on $[0, \mu(\mathbb R)]$ under $G_\mu$. For convex $\varphi : \mathbb R \to \mathbb R$ and $\mu \in \mathcal M$, $\int \varphi\,d\mu$ is defined in $(-\infty, \infty]$, because $\varphi$ is bounded below by an affine function.

- $\mu, \nu \in \mathcal M$ are in *convex order*, $\mu \preceq_C \nu$, if $\int \varphi\,d\mu \le \int \varphi\,d\nu$ for every convex $\varphi : \mathbb R \to \mathbb R$.
- $\nu$ is greater than $\mu$ in the *extended convex order*, $\mu \preceq_E \nu$, if $\int \varphi\,d\mu \le \int \varphi\,d\nu$ for every nonnegative convex $\varphi : \mathbb R \to \mathbb R$.
- For $\mu, \nu \in \mathcal M$ of the same mass, a *martingale transport plan* from $\mu$ to $\nu$ is a Borel measure $\pi$ on $\mathbb R \times \mathbb R$ with marginals $\mu$ and $\nu$ such that $\int \rho(x) (y - x)\,d\pi(x, y) = 0$ for every bounded measurable $\rho : \mathbb R \to \mathbb R$; their set is $\Pi_M(\mu, \nu)$. For probability measures this is the notion of [martingale transport plans](martingale-transport-plans.md), and $\preceq_C$ restricted to probability measures is the [convex order](convex-order.md).

## Depends on

- [Convex order of probability measures on the line](convex-order.md)
- [Martingale transport plans](martingale-transport-plans.md)
- [Couplings](../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/couplings.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.1 (the space $\mathcal M$, transport plans between finite measures, condition (4)), Definition 2.1, Section 1.2 (quantile functions) and Definition 4.3.
