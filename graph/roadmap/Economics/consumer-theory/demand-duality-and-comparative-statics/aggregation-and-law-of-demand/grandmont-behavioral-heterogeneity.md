# Grandmont behavioral heterogeneity theorem

When households are obtained from a common demand by rescaling units of goods, and the distribution of rescaling parameters is flat, aggregate budget shares become almost insensitive to prices, and on convex sets of prices where every aggregate share exceeds $n\kappa(g)$, with $\kappa(g)$ the flatness measure below, market demand obeys the law of demand.

**Setting.** Let $f:\mathbb{R}^n_{++}\times(0,\infty)\to\mathbb{R}^n_+$ be measurable and satisfy $p\cdot f(p,m)=m$, with budget shares $w_i(p,m)=p_if_i(p,m)/m\in[0,1]$. Household $\alpha\in\mathbb{R}^n$ has demand $x_i^{\alpha}(p,m)=e^{\alpha_i}f_i(e^{\alpha}\odot p,m)$, where $e^{\alpha}\odot p=(e^{\alpha_1}p_1,\dots,e^{\alpha_n}p_n)$. Parameters have a $C^1$ density $g$ with integrable partial derivatives, and every household has income $m>0$. Aggregate demand and shares are

$$
F(p)=\int x^{\alpha}(p,m)\,g(\alpha)\,d\alpha,\qquad W_i(p)=\frac{p_iF_i(p)}{m},
$$

and the flatness measure is $\kappa(g)=\max_j\int\lvert\partial g/\partial\alpha_j\rvert\,d\alpha$.

**Theorem (Grandmont 1992).** For all $i,j$ and $p$,

$$
\Bigl\lvert\frac{\partial W_i}{\partial\log p_j}(p)\Bigr\rvert\le\kappa(g).
$$

Consequently, on any convex set of prices where $\min_iW_i(p)>n\,\kappa(g)$, market demand $F$ is strictly monotone, hence satisfies the weak axiom at the fixed income $m$; as $\kappa(g)\to0$ the variation of every aggregate share between any two fixed prices tends to zero, and any pointwise limit has constant budget shares, as Cobb-Douglas demand does. The shares themselves need not converge.

## Depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)
- [Cobb-Douglas expenditure shares equal the exponents](../../cobb-douglas-demand/cobb-douglas-demand-shares.md)

## Proof depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)

## Expansion

- Substitute $s=\alpha+\log p$ to write $W_i(p)=\int w_i(e^{s},m)\,g(s-\log p)\,ds$; differentiate under the integral and use $0\le w_i\le1$.
- With $u_i=v_i/p_i$, $v^{\top}DF(p)v=m\bigl(u^{\top}Gu-\sum_iW_iu_i^2\bigr)$ where $G_{ij}=\partial W_i/\partial\log p_j$, and $\lVert G\rVert\le n\,\kappa(g)$.
- Strict monotonicity at fixed income $m$ implies the weak axiom because $p\cdot F(p)=q\cdot F(q)=m$.

## Sources

- [Grandmont (1992), Transformations of the commodity space, behavioral heterogeneity, and the aggregation problem, Journal of Economic Theory 57](https://doi.org/10.1016/s0022-0531(05)80038-9)
