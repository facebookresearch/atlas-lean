# Observed order under a power-law error

Let $h_1 > 0$, $r > 1$ and $h_k = r^{k-1} h_1$ for $k = 1, 2, 3$, and let $f(h)$ be the value of an output quantity computed on a grid of spacing $h$, with $f_k = f(h_k)$.

**Theorem (exact power law).** Suppose $f(h_k) = f^\ast + C h_k^{\,p}$ for $k = 1, 2, 3$, with constants $f^\ast$, $C \ne 0$ and $p > 0$. Then $f_2 - f_1 = C h_1^{\,p}(r^p - 1) \ne 0$ and $(f_3 - f_2)/(f_2 - f_1) = r^p > 0$, so the [observed order of accuracy](observed-order-of-accuracy.md) is defined and $\hat p = p$. Moreover

$$f^\ast = f_1 + \frac{f_1 - f_2}{r^p - 1} ,$$

so the three values determine $p$, $C$ and $f^\ast$.

The value $f^\ast$ is the generalized Richardson extrapolation of $f_1$ and $f_2$ to zero spacing; with the formal order in place of $p$ it is the classical extrapolation, and with $\hat p$ it is the estimate used in grid convergence studies. The theorem follows by direct algebra.

**Remark (asymptotic range, derived here rather than stated by the sources).** Suppose $f(h) = f^\ast + C h^p + R(h)$ for $0 < h \le h_0$, with $h_0 > 0$, $C \ne 0$, real $p > 0$ and $|R(h)| \le K h^q$ for constants $K \ge 0$ and $q > p$. Then $\hat p(h_1)$ is defined for all sufficiently small $h_1 > 0$ with $r^2h_1 \le h_0$, and tends to $p$ as $h_1 \to 0$. Indeed, $(f_3 - f_2)/(f_2 - f_1) = r^p\,(1 + \delta)/(1 + \delta')$ with $|\delta|, |\delta'| \le c\,h_1^{q-p}$ for a constant $c$ depending on $C$, $K$, $p$, $q$ and $r$, and the logarithm is continuous at $r^p$. Thus the observed order approaches the leading exponent once the higher-order terms become small relative to the leading one. This argument covers both the remainder model of Oberkampf and Trucano and the finite integer-power error expansion used by ITTC. Those sources motivate the asymptotic regime; the limit argument here is a derived observation, not an additional sourced main clause.

## Depends on

- [Observed order of accuracy](observed-order-of-accuracy.md)

## Related topics

- [Richardson extrapolation of the centered difference quotient](../quadrature-interpolation-and-differentiation/numerical-differentiation/richardson-extrapolation-of-the-centered-difference.md): the same cancellation applied to a difference quotient with known order.

## Sources

- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, sections "Order of Grid Convergence", "Asymptotic Range of Convergence" (constancy of $C = E/h^p$) and "Richardson Extrapolation" (the generalized formula $f_{h=0} \approx f_1 + (f_1 - f_2)/(r^p - 1)$), and the worked example with $p = 1.786170$ and extrapolated pressure recovery $0.97130$. <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
- W. L. Oberkampf and T. G. Trucano, *Verification and Validation in Computational Fluid Dynamics*, Sandia Report SAND2002-0529, Sandia National Laboratories, March 2002, Section 3.3.3, "A posteriori Error Estimates": Assumptions 1–3 (Assumption 3 being the asymptotic range), the error model Eq. (5) and Richardson extrapolation, Eqs. (6)–(8), and the three-grid observed order, Eq. (11), stated under the assumption that the grids are in the asymptotic regime. Published as *Progress in Aerospace Sciences* 38(3) (2002), 209–272, doi:10.1016/S0376-0421(02)00005-2; the section and equation numbers given here are those of the report. <https://www.osti.gov/servlets/purl/793406>
- International Towing Tank Conference, *Uncertainty Analysis in CFD Verification and Validation, Methodology and Procedures*, ITTC Recommended Procedures and Guidelines 7.5-03-01-01, Revision 04, effective 2021, Section 4.2, "Generalized Richardson Extrapolation" (a finite integer-power error expansion and one-term estimates of the error and order, Eqs. (11) and (12)), and Section 4.3, "Estimating Errors and Uncertainties with Correction Factor" (an estimate for the limiting order and the correction factor of Eq. (16) approaching $1$ in the asymptotic range). These motivate the remark's error model, not its precise limit statement. <https://www.ittc.info/media/9765/75-03-01-01.pdf>
