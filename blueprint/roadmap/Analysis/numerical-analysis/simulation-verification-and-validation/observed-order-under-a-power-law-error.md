# Observed order under a power-law error

Let $h_1 > 0$, $r > 1$ and $h_k = r^{k-1} h_1$ for $k = 1, 2, 3$, and let $f(h)$ be the value of an output quantity computed on a grid of spacing $h$, with $f_k = f(h_k)$.

**Theorem.**

1. **Exact power law.** Suppose $f(h_k) = f^\ast + C h_k^{\,p}$ for $k = 1, 2, 3$, with constants $f^\ast$, $C \ne 0$ and $p > 0$. Then $f_2 - f_1 = C h_1^{\,p}(r^p - 1) \ne 0$ and $(f_3 - f_2)/(f_2 - f_1) = r^p > 0$, so the [observed order of accuracy](observed-order-of-accuracy.md) is defined and $\hat p = p$. Moreover

    $$f^\ast = f_1 + \frac{f_1 - f_2}{r^p - 1} ,$$

    so the three values determine $p$, $C$ and $f^\ast$.

2. **Asymptotic range.** Suppose instead $f(h) = f^\ast + C h^p + R(h)$ for $0 < h \le h_0$, with $C \ne 0$, $p > 0$ and $|R(h)| \le K h^q$ for constants $K \ge 0$ and $q > p$. Then for all sufficiently small $h_1$ (with $r^2 h_1 \le h_0$) the observed order $\hat p(h_1)$ of the values at $h_1, r h_1, r^2 h_1$ is defined, and $\hat p(h_1) \to p$ as $h_1 \to 0$.

The value $f^\ast$ in clause 1 is the generalized Richardson extrapolation of $f_1$ and $f_2$ to zero spacing; with the formal order in place of $p$ it is the classical extrapolation, and with $\hat p$ it is the estimate used in grid convergence studies. Clause 2 is what makes the three-grid test meaningful: the observed order approaches the leading exponent only once the higher-order terms are small against the leading one, which is what *the grids are in the asymptotic range* means. Clause 1 is direct algebra; for clause 2, $(f_3 - f_2)/(f_2 - f_1) = r^p\,(1 + \delta)/(1 + \delta')$ with $|\delta|, |\delta'| \le c\, h_1^{\,q - p}$ for a constant $c$ depending on $C$, $K$, $p$, $q$ and $r$, and the logarithm is continuous at $r^p$.

## Depends on

- [Observed order of accuracy](observed-order-of-accuracy.md)

## Related topics

- [Richardson extrapolation of the centered difference quotient](../numerical-differentiation/richardson-extrapolation-of-the-centered-difference.md): the same cancellation applied to a difference quotient with known order.

## Sources

- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, sections "Order of Grid Convergence", "Asymptotic Range of Convergence" (constancy of $C = E/h^p$) and "Richardson Extrapolation" (the generalized formula $f_{h=0} \approx f_1 + (f_1 - f_2)/(r^p - 1)$), and the worked example with $p = 1.786170$ and extrapolated pressure recovery $0.97130$. <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
- W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational Fluid Dynamics*, Sandia Report SAND2002-0529, Sandia National Laboratories, March 2002, Section 3.3: the effective (observed) order of a discretization, Richardson extrapolation, and its misuse outside the asymptotic region. <https://www.osti.gov/servlets/purl/793406>
