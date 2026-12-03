# Strassen's theorem on the line

In the notation of the page on [convex order for finite measures](convex-order-of-finite-measures.md), let $\mu, \nu \in \mathcal M$. There is a martingale transport plan from $\mu$ to $\nu$, that is, $\Pi_M(\mu, \nu) \ne \emptyset$, if and only if $\mu \preceq_C \nu$.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Martingale transport plans from finitely many atoms](martingale-transport-plans-from-finitely-many-atoms.md)
- [Approximating a measure from below in the convex order](approximating-a-measure-from-below-in-the-convex-order.md)
- [Weak limits of martingale transport plans](weak-limits-of-martingale-transport-plans.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof

*Necessity.* For $\pi \in \Pi_M(\mu, \nu)$ with disintegration $(\pi_x)$ and convex $\varphi$, Jensen's inequality for the probability measures $\pi_x$, which have barycenter $x$, gives

$$\int \varphi\,d\nu = \int \int \varphi(y)\,d\pi_x(y)\,d\mu(x) \ge \int \varphi\,d\mu.$$

*Sufficiency.* Both measures have the same mass $k$; for $k = 0$ the zero measure is a plan, and otherwise divide by $k$, so let $\mu \preceq_C \nu$ be probability measures. The approximation lemma gives finitely supported $\mu_n \preceq_C \mu$ converging weakly to $\mu$, and $\mu_n \preceq_C \nu$; the atomic case gives $\pi_n \in \Pi_M(\mu_n, \nu)$. All marginals $\mu_n$ and $\nu$ are below $\nu$ in the convex order, so the lemma on weak limits applies: a subsequence of $(\pi_n)$ converges weakly to a martingale transport plan whose marginals are the weak limits $\mu$ of $\mu_n$ and $\nu$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.2, Theorem 2.6 with the necessity argument after it, and the proof of sufficiency at the end of Section 2.3. The source attributes sufficiency to Strassen (1965).
