# Stokey limits to growth and the inverted-U pollution path

When cleaner techniques cost output, the optimal policy uses the dirtiest technique below an income threshold and tightens above it; pollution then rises and later falls with income whenever marginal utility declines faster than consumption rises.

**Setting.** Potential output is $y>0$. Choosing a technique $z\in(0,1]$ yields consumption $c=zy$ and pollution $P=z^{\beta}y$ with $\beta>1$, so $z=1$ is the dirtiest technique. The planner maximizes

$$
U(zy)-D(z^{\beta}y),\qquad U(c)=\frac{c^{1-\sigma}}{1-\sigma},\quad D(P)=\frac{B}{\gamma}P^{\gamma},
$$

with $\sigma>0$, $\sigma\ne1$ (or $U=\log c$ for $\sigma=1$), $B>0$ and $\gamma\ge1$.

**Theorem (Stokey 1998, static model).** Let $y^*=(B\beta)^{-1/(\sigma+\gamma-1)}$. The optimal technique is $z^*(y)=1$ for $y\le y^*$ and

$$
z^*(y)=\left(\frac{y}{y^*}\right)^{-(\sigma+\gamma-1)/(\sigma+\beta\gamma-1)}<1\quad\text{for }y>y^*.
$$

Optimal pollution equals $y$ for $y\le y^*$ and is proportional to $y^{(\beta-1)(1-\sigma)/(\sigma+\beta\gamma-1)}$ for $y>y^*$. Hence if $\sigma>1$, pollution is increasing on $(0,y^*]$ and strictly decreasing on $(y^*,\infty)$: an inverted-U in income.

## Depends on

- [Economy of polluting firms with abatement costs](emission-abatement-cost-economy.md)

## Proof depends on

None.

## Sources

- [Stokey (1998), Are There Limits to Growth?, International Economic Review 39, 1](https://doi.org/10.2307/2527228)
