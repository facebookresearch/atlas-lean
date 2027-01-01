# Quah's law of demand with price-dependent income

When incomes come from endowments valued at current prices, market excess demand obeys the law of demand on a normalized set of prices if the fixed-income price effect and the endowment-income effect together have a nonpositive quadratic form in the directions that keep the normalization, for example if each of the two has. Quah gives primitive conditions for a restricted law of demand.

**Setting.** A population of households $h$ with probability measure $\mu$; household $h$ has endowment $\omega^h\in\mathbb{R}^n_+\setminus\{0\}$, so that its income $p\cdot\omega^h$ is positive, and a $C^1$ demand $f^h(p,m)$ with $p\cdot f^h=m$. Market excess demand is

$$
Z(p)=\int\Bigl(f^h\bigl(p,p\cdot\omega^h\bigr)-\omega^h\Bigr)\,d\mu(h),
$$

with differentiation under the integral assumed valid. Its Jacobian is $DZ(p)=\int D_pf^h\,d\mu+\int\partial_mf^h\,(\omega^h)^{\top}\,d\mu$, derivatives taken at $m=p\cdot\omega^h$.

**Derivative criterion on normalized prices.** Set $U$ to be a convex slice of strictly positive prices with a fixed positive linear normalization. At $m=p\cdot\omega^h$, write $DZ=\int[S^h+(\partial_m f^h)(\omega^h-f^h)^\top] \,d\mu$. If the quadratic form of this matrix is nonpositive for all slice directions at every $p\in U$, then $Z$ is monotone on $U$. If the form is strictly negative for every nonzero slice direction at every $p\in U$, then $Z$ is strictly monotone on $U$. On an unnormalized price domain, proportional prices preclude strict monotonicity. Quah (1997) gives sufficient conditions involving preference heterogeneity and independence of preference and income distributions for a restricted law of demand.

## Depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)

## Proof depends on

- [Monotone (law of demand) demand function](monotone-market-demand.md)

## Expansion

- Compute DZ by the chain rule, separating the fixed-income price effect from the effect of prices on endowment income.
- If both terms have nonpositive quadratic form in the slice directions, or if only their sum has, the quadratic form of DZ is nonpositive there, and integrating along segments in the convex set gives monotonicity. The endowment-income term alone cannot be negative semidefinite in all directions: at the direction $p$ itself its form is $\int p\cdot\omega^h\,d\mu>0$ by Walras law.
- Verify the condition on the endowment-income term from Quah primitive conditions by integrating income effects over the endowment distribution.

## Sources

- [Quah (1997), The law of demand when income is price dependent, Econometrica 65](https://doi.org/10.2307/2171742)
