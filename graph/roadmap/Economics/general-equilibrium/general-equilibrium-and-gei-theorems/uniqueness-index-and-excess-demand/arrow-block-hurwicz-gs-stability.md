# Arrow-Block-Hurwicz global stability under gross substitutes

When every good is a strict gross substitute for every other, the equilibrium price ray is unique and continuous tatonnement converges to it from every positive starting price.

**Setting.** Let $z:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$, $\ell\ge 2$, be $C^1$, homogeneous of degree zero, satisfy Walras' law, and satisfy strict gross substitutes:

$$
\frac{\partial z_k}{\partial p_j}(p)>0\qquad\text{for all }p\text{ and all }j\neq k .
$$

Assume an equilibrium $p^*\in\mathbb{R}^\ell_{++}$ exists. Consider $\dot p_k=\kappa_k z_k(p)$ with speeds $\kappa_k>0$.

**Theorem (Arrow, Block and Hurwicz 1959).** (i) $z(p)=0$ if and only if $p=\alpha p^*$ for some $\alpha>0$. (ii) For every $p(0)\in\mathbb{R}^\ell_{++}$ the tatonnement path exists for all $t\ge 0$, stays in $\mathbb{R}^\ell_{++}$, and converges to $\alpha p^*$, where $\alpha>0$ is fixed by

$$
\alpha^2\sum_k\frac{(p^*_k)^2}{\kappa_k}=\sum_k\frac{p_k(0)^2}{\kappa_k}.
$$

## Depends on

- [Continuous tatonnement process](continuous-tatonnement-process.md)

## Proof depends on

None.

## Expansion

- Uniqueness: if $p$ is an equilibrium not proportional to $p^*$, rescale so $p\ge p^*$ with equality in some coordinate $k$; gross substitutes give $z_k(p)>z_k(p^*)=0$, a contradiction.
- Invariance: Walras' law makes $\sum_k p_k^2/\kappa_k$ constant along paths.
- Lyapunov: $\max_k p_k/p^*_k$ strictly decreases and $\min_k p_k/p^*_k$ strictly increases off the ray, which keeps prices positive and bounded.
- LaSalle's invariance principle on the invariant ellipsoid yields convergence to its unique equilibrium.

## Sources

- [Arrow, K. J., Block, H. D. and Hurwicz, L. (1959). On the Stability of the Competitive Equilibrium, II. Econometrica 27, 82-109.](https://doi.org/10.2307/1907779)
