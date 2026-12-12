# Dattner-Klaassen theorem: integral-matching direct estimators attain the root-n rate for ODEs linear in functions of the parameters

For ODE systems linear in functions of the parameters, integral-matching estimators have closed form, avoid solving the ODE, and are root-n consistent.

Let $x'(t)=g(x(t))\theta$ on $[0,T]$, with $g$ a known continuously differentiable matrix-valued function and $\theta\in\mathbb R^p$, observed as $Y_j=x(t_j)+\varepsilon_j$ with independent errors of mean zero and finite variance. Integrating gives $x(t)=x(0)+G(t)\theta$ with $G(t)=\int_0^tg(x(s))ds$. Let $\hat x_n$ be a nonparametric estimator of $x$ with the source's uniform consistency rate, $\hat G_n(t)=\int_0^tg(\hat x_n(s))ds$, and let $(\hat\xi_n,\hat\theta_n)$ minimize $\int_0^T|\hat x_n(t)-\xi-\hat G_n(t)\theta|^2dt$.

**Theorem (Dattner and Klaassen, 2015).** Under the hypotheses above, the minimizer has an explicit least-squares formula, and, if the matrix $\int_0^T(G(t)-\bar G)^{\top}(G(t)-\bar G)\,dt$ is nonsingular, it is $\sqrt n$-consistent:

$$
\bigl|\hat\theta_n-\theta_0\bigr|=O_P(n^{-1/2}),\qquad \bigl|\hat\xi_n-x(0)\bigr|=O_P(n^{-1/2}).
$$

Here $\bar G=T^{-1}\int_0^TG(t)dt$; nonsingularity is the identifiability condition of the integral equation, and the estimators serve as starting points for one-step efficient estimators.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. ODEs linear in functions of the parameters and their integral form.
2. Plug-in of a nonparametric state estimator and stability of the integral equation (Gronwall-type bounds).
3. Closed-form least-squares integral-matching estimator.
4. Root-n rate and conditions for it.

## Sources

- [I. Dattner and C. A. J. Klaassen, *Optimal rate of direct estimators in systems of ordinary differential equations linear in functions of the parameters*, Electronic Journal of Statistics 9(2) (2015), 1939-1973.](https://doi.org/10.1214/15-EJS1053)
