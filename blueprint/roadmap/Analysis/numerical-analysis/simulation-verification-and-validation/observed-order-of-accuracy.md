# Observed order of accuracy

Let a discretized model be solved on three grids with spacings $h_1 < h_2 < h_3$ in a constant refinement ratio $r = h_2/h_1 = h_3/h_2 > 1$, so that grid 1 is the finest, and let $f_1, f_2, f_3$ be the values of one output quantity computed on them (a solution functional such as a drag coefficient, or the solution at a fixed point). When $f_2 \ne f_1$ and

$$\rho = \frac{f_3 - f_2}{f_2 - f_1} > 0 ,$$

the **observed order of accuracy** of the three values is

$$\hat p = \frac{\ln \rho}{\ln r} .$$

The condition $\rho > 0$ says only that the two successive differences have one sign. When $\rho > 1$, that is $\hat p > 0$, the differences shrink from the coarser pair to the finer one. That indicates convergence only when the values follow an asymptotic power law with positive exponent ([Observed order under a power-law error](observed-order-under-a-power-law-error.md)), and three values at fixed spacings cannot establish that they do: they say nothing about the limit of zero spacing in either direction. When $0 < \rho \le 1$ the differences do not shrink on these grids; for example $r = 2$ and $(f_1, f_2, f_3) = (1, 2, 2.5)$ give $\rho = 1/2$ and $\hat p = -1$, a pattern that pre-asymptotic grids of a convergent computation can also produce. The observed order is undefined for oscillatory values ($\rho < 0$) and for a vanishing difference ($f_2 = f_1$). The observed order is compared with the formal order of the scheme, the exponent of the leading term of its truncation error: agreement is evidence that the grids are in the asymptotic range, and a lower observed order points to a defect, an under-resolved feature, a non-smooth solution or a reduced-order boundary treatment. [Observed order under a power-law error](observed-order-under-a-power-law-error.md) states when $\hat p$ recovers the true order.

## Sources

- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, sections "Order of Grid Convergence" (the error model $E = f(h) - f_{\mathrm{exact}} = C h^p + \text{H.O.T.}$ and the three-grid formula $p = \ln\big((f_3 - f_2)/(f_2 - f_1)\big)/\ln r$) and "Example Grid Convergence Study". <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
- W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational Fluid Dynamics*, Sandia Report SAND2002-0529, Sandia National Laboratories, March 2002, Section 3.3, "Role of Computational Error Estimation in Verification Testing". <https://www.osti.gov/servlets/purl/793406>
