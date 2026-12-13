# Hardy–Littlewood rearrangement inequality

Let $(\Omega,\mathcal{F},P)$ be a probability space. For a bounded random variable $X$, a quantile function of $X$ is a function $q_X\colon(0,1)\to\mathbb{R}$ with $P(X\lt q_X(t))\le t\le P(X\le q_X(t))$ for every $t\in(0,1)$. Two quantile functions of $X$ agree except at countably many $t$, so the integral below does not depend on the choice.

**Theorem (Hardy–Littlewood inequality).** For all bounded random variables $X$ and $Y$ on $(\Omega,\mathcal{F},P)$ with quantile functions $q_X$ and $q_Y$,

$$
E[XY]\le\int_0^1 q_X(t)\,q_Y(t)\,dt.
$$

## Proof route

Adding constants to $X$ and $Y$ changes both sides by the same amount, because $\int_0^1 q_X(t)\,dt=E[X]$, so one may assume $X,Y\ge 0$. Then

$$
E[XY]=\int_0^\infty\int_0^\infty P(X>s,\ Y>u)\,ds\,du\le\int_0^\infty\int_0^\infty\min\bigl(P(X>s),P(Y>u)\bigr)\,ds\,du.
$$

If $U$ is uniformly distributed on $(0,1)$, then $q_X(U)$ and $q_Y(U)$ have the laws of $X$ and $Y$ and satisfy $P(q_X(U)>s,\ q_Y(U)>u)=\min\bigl(P(X>s),P(Y>u)\bigr)$, because both events are, up to null sets, upper intervals of $U$. Applying the same layer-cake identity to $q_X(U)\,q_Y(U)$ shows that the right side equals $\int_0^1 q_X(t)\,q_Y(t)\,dt$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Theorem A.28.
