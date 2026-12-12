# Benhabib-Farmer indeterminacy under increasing returns

In a one-sector growth model with productive externalities, the steady state becomes a sink, so equilibria are indeterminate and sunspot equilibria exist, exactly when the equilibrium labor demand curve slopes upward more steeply than the labor supply curve.

**Setting.** Time is continuous. Private technology is $y=k^{\alpha}n^{\beta}X$ with $\alpha,\beta>0$, $\alpha+\beta=1$, where the externality $X=\bar k^{\alpha\theta}\bar n^{\beta\theta}$, $\theta\ge0$, depends on aggregates; in equilibrium $y=k^{a}n^{b}$ with $a=\alpha(1+\theta)$, $b=\beta(1+\theta)$, and assume $a<1$. Capital evolves as $\dot k=y-\delta_kk-c$ with $\delta_k>0$, and households maximize $\int_0^\infty e^{-\rho t}\big(\log c-\frac{n^{1-\chi}}{1-\chi}\big)dt$ with $\rho>0$ and $\chi\le0$, $\chi\ne1$. In logarithms, the equilibrium labor demand curve $\log w=\log\beta+a\log k+(b-1)\log n$ has slope $b-1$ in $\log n$, and labor supply $\log w=\log c-\chi\log n$ has slope $-\chi$.

**Theorem (Benhabib and Farmer 1994).** The economy has a unique interior steady state. It is a sink of the equilibrium dynamics in $(k,c)$, so that a continuum of equilibria converges to it from any nearby initial capital and stationary sunspot equilibria exist nearby, if and only if

$$
b-1>-\chi,
$$

that is, labor demand slopes upward and more steeply than labor supply. If $b-1<-\chi$, the steady state is a saddle and the equilibrium is locally unique within the local dynamics. The equality case $b-1=-\chi$ is excluded: the intratemporal equation is singular and the two-dimensional argument does not apply.

## Depends on

- [Stationary sunspot equilibrium](../olg-bubbles-and-dynamic-efficiency/stationary-sunspot-equilibrium.md)

## Proof depends on

- [Blanchard-Kahn determinacy theorem](../../new-keynesian-dsge-and-determinacy/blanchard-kahn-determinacy-theorem.md)

## Expansion

- Use the intratemporal condition to solve for $n$ as a function of $(k,c)$, then write the two-dimensional system for $(k,c)$ from accumulation and the Euler equation with private marginal product $\alpha y/k$.
- Linearize at the steady state; the trace and determinant of the Jacobian are rational functions of $a$, $b$, $\chi$, $\rho$ and $\delta_k$, and the sign of the determinant switches exactly when $b-1+\chi$ changes sign.
- With one predetermined variable, a sink means both roots have negative real parts, so the Blanchard-Kahn count fails and equilibria are indeterminate; randomizing over the continuum of convergent paths yields sunspot equilibria.

## Sources

- [Benhabib and Farmer, Indeterminacy and increasing returns, Journal of Economic Theory 63 (1994)](https://doi.org/10.1006/jeth.1994.1031)
