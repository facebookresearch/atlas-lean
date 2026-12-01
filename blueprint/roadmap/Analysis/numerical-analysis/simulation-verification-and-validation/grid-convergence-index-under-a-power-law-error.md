# Grid convergence index under a power-law error

Let $h_1 > 0$, $r > 1$ and $h_k = r^{k-1} h_1$ for $k = 1, 2, 3$, and let $f_1, f_2, f_3$ be the values of an output quantity on these grids, with $f_1 \ne 0$ and $f_2 \ne 0$. For an exponent $q > 0$ and a safety factor $F_s > 0$, let $\mathrm{GCI}_{12}(q)$ and $\mathrm{GCI}_{23}(q)$ be the fine-grid [grid convergence indices](grid-convergence-index.md) of the pairs $(f_1, f_2)$ and $(f_2, f_3)$ computed with exponent $q$.

**Theorem.**

1. **What the index measures under an exact power law.** Suppose $f_k = f^\ast + C h_k^{\,p}$ for $k = 1, 2, 3$, with constants $f^\ast$, $C \ne 0$ and $p > 0$. Then $\mathrm{GCI}_{12}(p) = F_s\,|f_1 - f^\ast|/|f_1|$: computed with the true exponent, the index is $F_s$ times the true relative discretization error of the fine-grid value, so for $F_s \ge 1$ the value $f^\ast$ lies in the band $|f - f_1| \le \mathrm{GCI}_{12}(p)\,|f_1|$. Under the same hypothesis the [observed order](observed-order-of-accuracy.md) is $\hat p = p$, so the same holds with $\hat p$ in place of $p$.
2. **The three-grid quotient is an identity.** Suppose only that $\rho = (f_3 - f_2)/(f_2 - f_1) > 1$, so that $\hat p$ is defined and positive. Then, with no assumption on how the values depend on $h$,

    $$\mathrm{GCI}_{23}(\hat p) = r^{\hat p}\,\frac{|f_1|}{|f_2|}\,\mathrm{GCI}_{12}(\hat p), \qquad\text{so}\qquad \frac{\mathrm{GCI}_{23}(\hat p)}{r^{\hat p}\,\mathrm{GCI}_{12}(\hat p)} = \frac{|f_1|}{|f_2|} .$$

Clause 1 follows from $f_2 - f_1 = C h_1^{\,p}(r^p - 1)$ and $f_1 - f^\ast = C h_1^{\,p}$, together with [the observed order under a power-law error](observed-order-under-a-power-law-error.md). Clause 2 follows from $r^{\hat p} = \rho$, that is $|f_3 - f_2| = r^{\hat p}|f_2 - f_1|$, which holds by the definition of $\hat p$.

Grid convergence studies often report the quotient of clause 2 and read a value near $1$ as a sign that the grids are in the asymptotic range; the source of the definitions recommends this check. Clause 2 shows that, when the exponent is the observed order from the same three grids, the quotient is always exactly $|f_1/f_2|$, so it is close to $1$ whenever the fine and medium values are close, asymptotic or not. For example, $r = 2$ and $(f_1, f_2, f_3) = (1, 1.001, 1.101)$ give $\hat p = \log_2 100 \approx 6.6$, far from any usual formal order, and a quotient of $1/1.001$. In the worked example of the source, $f_1 = 0.97050$ and $f_2 = 0.96854$, and the quotient it reports, $1.002019$, agrees with $|f_1/f_2| = 1.00202$ up to the rounding of the printed indices it is computed from; the source's program prints the reciprocal. Evidence for the asymptotic range comes instead from comparing $\hat p$ with the formal order of the scheme and, with four or more grids, from checking that $\hat p$ is stable from one triple of grids to the next; these support, but cannot prove, that the grids are in that range. Outside that range the index is an estimate, and the safety factor is intended to allow for the error in using $\hat p$ for the true exponent; it is not a guaranteed bound.

## Depends on

- [Grid convergence index](grid-convergence-index.md)
- [Observed order of accuracy](observed-order-of-accuracy.md)

## Proof depends on

- [Observed order under a power-law error](observed-order-under-a-power-law-error.md)

## Sources

- J. W. Slater, *Examining Spatial (Grid) Convergence*, NASA Glenn Research Center, NPARC Alliance CFD Verification and Validation tutorial, page last updated 10 February 2021, section "Grid Convergence Index (GCI)" (the recommended asymptotic-range check $\mathrm{GCI}_{23} = r^p\,\mathrm{GCI}_{12}$), "Example Grid Convergence Study" (quotient $1.002019$) and "VERIFY" (ratio $0.997980$). <https://www.grc.nasa.gov/WWW/wind/valid/tutorial/spatconv.html>
