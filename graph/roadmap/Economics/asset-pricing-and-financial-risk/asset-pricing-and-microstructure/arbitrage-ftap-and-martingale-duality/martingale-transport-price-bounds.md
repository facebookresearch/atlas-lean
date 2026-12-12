# Model-independent price bounds via martingale optimal transport duality

Given the risk-neutral laws of an asset price at two dates, the largest model price of a payoff over martingale couplings with these laws equals the cheapest cost of a semi-static superhedge built from vanilla options at both dates and a dynamic stock position.

**Setting.** Let $\mu,\nu$ be probability measures on $\mathbb{R}$ with finite first moments and $\mu\le\nu$ in convex order. Let $\mathcal{M}(\mu,\nu)$ be the set of probability measures $\pi$ on $\mathbb{R}^2$ with marginals $\mu$ and $\nu$ under which the coordinates satisfy $E_\pi[Y\mid X]=X$; these are the [martingale pricing measures](equivalent-martingale-measure.md) consistent with the marginals, and the set is nonempty. Let $c:\mathbb{R}^2\to\mathbb{R}$ be upper semicontinuous with $|c(x,y)|\le K(1+|x|+|y|)$ for a constant $K$. A semi-static superhedge is a triple of Borel functions $(\varphi,\psi,h)$ with $\varphi\in L^1(\mu)$, $\psi\in L^1(\nu)$, $h$ bounded, and

$$
\varphi(x)+\psi(y)+h(x)(y-x)\ge c(x,y)\qquad\text{for all }x,y\in\mathbb{R}.
$$

**Theorem (Beiglbock, Henry-Labordere and Penkner 2013).** One has

$$
\max_{\pi\in\mathcal{M}(\mu,\nu)}\int c\,d\pi=\inf\Big\{\int\varphi\,d\mu+\int\psi\,d\nu:\ (\varphi,\psi,h)\text{ a semi-static superhedge}\Big\},
$$

the maximum being attained; the dual infimum need not be attained.

## Expansion

- Weak duality: integrating the superhedge inequality against $\pi\in\mathcal{M}(\mu,\nu)$ kills the term $h(x)(y-x)$ by the martingale property.
- Compactness: $\mathcal{M}(\mu,\nu)$ is weakly compact, and upper semicontinuity with linear growth makes $\pi\mapsto\int c\,d\pi$ upper semicontinuous, giving attainment.
- Strong duality for bounded continuous $c$ via Kantorovich duality with a Lagrange multiplier for the martingale constraint and a minimax theorem; extend to upper semicontinuous $c$ of linear growth by monotone approximation.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Proof depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [M. Beiglböck, P. Henry-Labordère and F. Penkner, Model-independent bounds for option prices—a mass transport approach, Finance and Stochastics 17 (2013), 477–501](https://doi.org/10.1007/s00780-013-0205-8).
