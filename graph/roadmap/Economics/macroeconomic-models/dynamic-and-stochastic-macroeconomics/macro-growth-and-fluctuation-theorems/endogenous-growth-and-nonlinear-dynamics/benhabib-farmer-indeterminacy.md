# Benhabib-Farmer indeterminacy under increasing returns

In a one-sector growth model with productive externalities, the steady state becomes a sink, so equilibria are indeterminate and repeated extrinsic shocks can support stationary sunspot equilibria around it, exactly when the equilibrium labor demand curve slopes upward more steeply than the labor supply curve.

**Setting.** Time is continuous. Private technology is $y=k^{\alpha}n^{\beta}X$ with $\alpha,\beta>0$, $\alpha+\beta=1$, where the externality $X=\bar k^{\alpha\theta}\bar n^{\beta\theta}$, $\theta\ge0$, depends on aggregates; in equilibrium $y=k^{a}n^{b}$ with $a=\alpha(1+\theta)$, $b=\beta(1+\theta)$, and assume $a<1$. Capital evolves as $\dot k=y-\delta_kk-c$ with $\delta_k>0$, and households maximize $\int_0^\infty e^{-\rho t}\big(\log c-\frac{n^{1-\chi}}{1-\chi}\big)dt$ with $\rho>0$ and $\chi\le0$, $\chi\ne1$. In logarithms, the equilibrium labor demand curve $\log w=\log\beta+a\log k+(b-1)\log n$ has slope $b-1$ in $\log n$, and labor supply $\log w=\log c-\chi\log n$ has slope $-\chi$.

**Theorem (after Benhabib and Farmer 1994).** The economy has a unique interior steady state. It is a sink of the equilibrium dynamics in $(k,c)$, so that a continuum of perfect-foresight equilibria converges to it from any nearby initial capital, if and only if

$$
b-1>-\chi,
$$

that is, labor demand slopes upward and more steeply than labor supply. In this case there are also stationary sunspot equilibria nearby: nonconstant stationary processes $(k_t,c_t)$ in every neighbourhood of the steady state that are driven by extrinsic shocks alone and satisfy the accumulation equation and, in conditional expectation, the Euler equation for the marginal utility $1/c_t$. (Capital moves continuously, so such a process is not a function of a finite extrinsic chain, as it is on the page on stationary sunspot equilibria.) If $b-1<-\chi$, the steady state is a saddle and the equilibrium is locally unique within the local dynamics. The equality case $b-1=-\chi$ is excluded: the intratemporal equation is singular and the two-dimensional argument does not apply.

## Depends on

- [Stationary sunspot equilibrium](../olg-bubbles-and-dynamic-efficiency/stationary-sunspot-equilibrium.md)

## Proof depends on

- [Blanchard-Kahn determinacy theorem](../../new-keynesian-dsge-and-determinacy/blanchard-kahn-determinacy-theorem.md)

## Expansion

- Use the intratemporal condition to solve for $n$ as a function of $(k,c)$, then write the two-dimensional system for $(k,c)$ from accumulation and the Euler equation with private marginal product $\alpha y/k$.
- Linearize at the steady state; the trace and determinant of the Jacobian are rational functions of $a$, $b$, $\chi$, $\rho$ and $\delta_k$, and the sign of the determinant switches exactly when $b-1+\chi$ changes sign.
- With one predetermined variable, a sink means both roots have negative real parts, so the Blanchard-Kahn count fails and equilibria are indeterminate. Choosing one of the convergent paths at random at the first date does not give a stationary sunspot equilibrium: all these paths tend to the steady state, so an invariant law on them is concentrated there.
- For a stationary one the shocks have to go on. Choose a compact neighbourhood $U$ of the steady state that the perfect-foresight flow does not leave, and a continuous function $h\ge0$ that is positive at the steady state and zero near the boundary of $U$. At the times of a Poisson process let $1/c$ jump by $+\varepsilon h(k,c)$ or $-\varepsilon h(k,c)$ with probability $\frac12$ each; between these times $(k,c)$ follows the perfect-foresight equations. For small $\varepsilon>0$ the process stays in $U$. The jumps of $1/c$ have mean zero, so the Euler equation holds in conditional expectation, and since $k$ and $1/c$ are bounded, the transversality condition holds. The process is a Feller process on a compact set, so it has an invariant law. This law is not concentrated at the steady state, because the process jumps away from there.

## Sources

- [Benhabib and Farmer, Indeterminacy and increasing returns, Journal of Economic Theory 63 (1994)](https://doi.org/10.1006/jeth.1994.1031)
