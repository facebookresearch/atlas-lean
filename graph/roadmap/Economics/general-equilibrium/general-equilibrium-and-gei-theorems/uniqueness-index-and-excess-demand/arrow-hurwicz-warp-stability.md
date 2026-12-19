# Arrow-Hurwicz stability under the weak axiom

If aggregate excess demand satisfies the weak axiom against one equilibrium, every tatonnement path contained in a compact subset of the positive orthant has only equilibrium limit points. The weak axiom at every equilibrium then gives convergence to a single equilibrium.

**Setting.** Let $z:\mathbb{R}^\ell_{++}\to\mathbb{R}^\ell$ be locally Lipschitz, homogeneous of degree zero, with Walras' law. Let $p^*\in\mathbb{R}^\ell_{++}$ be an equilibrium with

$$
p^*\cdot z(p)>0\qquad\text{whenever }z(p)\neq 0 .
$$

Consider $\dot p=z(p)$ and assume every path starting in $\mathbb{R}^\ell_{++}$ remains in a compact subset of $\mathbb{R}^\ell_{++}$ for all $t\ge 0$.

**Theorem (Arrow and Hurwicz 1958).** (i) For every path, all limit points are equilibria and $\|p(t)\|=\|p(0)\|$. (ii) If $z$ satisfies the weak axiom, every path converges to a single equilibrium. (iii) In particular, if the equilibria form the single ray through $p^*$, then

$$
p(t)\to\frac{\|p(0)\|}{\|p^*\|}\,p^* .
$$

**Proof sketch.** Walras' law gives $\frac{d}{dt}\|p\|^2=0$. For each $c>0$,

$$
\frac{d}{dt}\tfrac12\|p-cp^*\|^2=(p-cp^*)\cdot z(p)=-c\,p^*\cdot z(p)\le 0,
$$

with equality only at equilibria, so LaSalle's principle gives (i). Under the weak axiom every equilibrium $q$ satisfies $q\cdot z(p)>0$ off equilibrium, so the distance to each limit point is nonincreasing, forcing a unique limit.

## Depends on

- [Continuous tatonnement process](continuous-tatonnement-process.md)
- [Weak axiom for market excess demand](weak-axiom-for-market-excess-demand.md)

## Proof depends on

None.

## Sources

- [Arrow, K. J. and Hurwicz, L. (1958). On the Stability of the Competitive Equilibrium, I. Econometrica 26, 522-552.](https://doi.org/10.2307/1907515)
