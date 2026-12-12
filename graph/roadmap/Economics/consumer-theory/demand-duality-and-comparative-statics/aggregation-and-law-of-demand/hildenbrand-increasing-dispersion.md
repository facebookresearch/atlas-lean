# Hildenbrand's increasing dispersion theorem

For a heterogeneous population, market demand obeys the law of demand when household Slutsky matrices are negative semidefinite and the average income effect matrix, which measures how dispersion of demand grows with income, is positive definite.

**Setting.** A population is a probability space of households $h$, each with a $C^1$ demand $f^h(p,m)\in\mathbb{R}^n_+$ satisfying $p\cdot f^h=m$, a fixed income $m^h>0$ independent of prices, and Slutsky matrix $S^h$. Market demand is $F(p)=\int f^h(p,m^h)\,d\mu(h)$; assume differentiation under the integral is valid. The average income effect matrix is

$$
M(p)=\int\partial_m\bigl(f^h(p,m)\,f^h(p,m)^{\top}\bigr)\big|_{m=m^h}\,d\mu(h),
$$

which is symmetric. *Increasing dispersion* means that $M(p)$ is positive definite.

**Theorem (Hildenbrand 1994).** If each $S^h(p,m^h)$ is negative semidefinite and $M(p)$ is positive definite for every $p$ in an open convex set $U$, then

$$
\frac{DF(p)+DF(p)^\top}{2}=\int\frac{S^h+(S^h)^\top}{2}\,d\mu-\frac12M(p)
$$

is negative definite on $U$, so $F$ is strictly monotone on $U$.

## Depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)

## Proof depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)
- [Kihlstrom-Mas-Colell-Sonnenschein weak-axiom theorem](../demand-systems-and-integrability/kms-weak-axiom-slutsky.md)

## Expansion

- Use $D_pf^h=S^h-(\partial_mf^h)(f^h)^{\top}$ and symmetrize the quadratic form: $v^{\top}(\partial_mf^h)(f^h)^{\top}v=\tfrac12v^{\top}\partial_m(f^hf^{h\top})v$.
- Integrate over households to obtain the displayed Jacobian; negative semidefinite plus negative definite is negative definite.
- A negative definite Jacobian on an open convex set implies strict monotonicity by integrating along segments.

## Sources

- [Hildenbrand (1994), Market Demand: Theory and Empirical Evidence, Princeton University Press](https://doi.org/10.1515/9781400863716)
- Hardle, Hildenbrand and Jerison (1991), Empirical evidence on the law of demand, Econometrica 59.
