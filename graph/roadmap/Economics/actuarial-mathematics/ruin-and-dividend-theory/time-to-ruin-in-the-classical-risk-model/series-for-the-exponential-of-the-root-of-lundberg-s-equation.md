# Series for the exponential of the root of Lundberg's equation

In the setting of the [time to ruin](time-to-ruin-and-its-laplace-transform.md), let $\delta > 0$, let $\rho = \rho(\delta)$ be the [positive root of Lundberg's fundamental equation](roots-of-lundberg-s-fundamental-equation.md), and write $p^{n*}$ for the $n$-fold convolution of the claim density $p$. Then for every $t \ge 0$

$$e^{-\rho t} = e^{-(\delta + \lambda)t/c} + \sum_{n=1}^\infty \frac{(\lambda/c)^n}{n!}\, t \int_0^\infty (x + t)^{n-1} e^{-(\delta + \lambda)(x + t)/c} p^{n*}(x)\, dx.$$

## Depends on

- [Time to ruin and its Laplace transform](time-to-ruin-and-its-laplace-transform.md): the model and $p$.
- [Roots of Lundberg's fundamental equation](roots-of-lundberg-s-fundamental-equation.md): $\rho(\delta)$.

## Proof depends on

The source obtains the series from Lagrange's implicit function theorem for analytic functions, applied to the equation $\rho = (\delta + \lambda)/c - (\lambda/c)\tilde p(\rho)$ with $j(z) = e^{-zt}$, and the formula for the $(n - 1)$-th derivative of $e^{-zt}\tilde p(z)^n$.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Section 3, the series for $e^{-\rho t}$ before (4).
