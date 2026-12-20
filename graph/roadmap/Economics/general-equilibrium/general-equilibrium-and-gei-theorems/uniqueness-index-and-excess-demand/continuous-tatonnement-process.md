# Continuous tatonnement process

The continuous tatonnement is the price dynamics in which every price moves in the direction of its own market excess demand, with no trade taking place until prices clear all markets.

**Setting.** Fix $\ell\ge 2$ goods and a market excess demand $z:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$ that is continuous, homogeneous of degree zero, and satisfies Walras' law $p\cdot z(p)=0$ for every $p\in\mathbb{R}^\ell_{++}$. An equilibrium price is a vector $p^*\in\mathbb{R}^\ell_{++}$ with $z(p^*)=0$.

**Definition (continuous tatonnement).** Let $H_1,\dots,H_\ell:\mathbb{R}\to\mathbb{R}$ be continuous and sign preserving, that is $H_k(0)=0$ and $H_k(x)x>0$ for $x\neq 0$. A continuous tatonnement path is a $C^1$ curve $p:[0,T)\to\mathbb{R}^\ell_{++}$ with

$$
\dot p_k(t)=H_k\big(z_k(p(t))\big),\qquad k=1,\dots,\ell .
$$

The standard case is $H_k(x)=\kappa_k x$ with adjustment speeds $\kappa_k>0$.

**Conventions.** In the standard case Walras' law gives

$$
\frac{d}{dt}\sum_{k=1}^{\ell}\frac{p_k(t)^2}{\kappa_k}=2\,p(t)\cdot z(p(t))=0,
$$

so the weighted sphere through $p(0)$ is invariant; this replaces an explicit price normalization. Rest points are exactly the equilibria. The process is globally stable if every path starting in $\mathbb{R}^\ell_{++}$ exists for all $t\ge 0$ and converges to an equilibrium.

## Depends on

- [Walras' law: exhausted budgets give excess demand of value zero](../../dot-product-excess-demand-eq-zero.md)

## Proof depends on

None.

## Sources

- [Arrow, K. J. and Hurwicz, L. (1958). On the Stability of the Competitive Equilibrium, I. Econometrica 26, 522-552.](https://doi.org/10.2307/1907515)
- [Arrow, K. J., Block, H. D. and Hurwicz, L. (1959). On the Stability of the Competitive Equilibrium, II. Econometrica 27, 82-109.](https://doi.org/10.2307/1907779)
