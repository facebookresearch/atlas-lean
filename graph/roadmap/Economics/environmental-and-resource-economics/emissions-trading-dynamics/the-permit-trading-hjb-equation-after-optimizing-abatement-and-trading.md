# The permit-trading HJB equation after optimizing abatement and trading

In the setting of [the closed-form value function for abatement and permit trading](closed-form-value-function-for-permit-abatement-and-trading.md), with $\varrho, \nu > 0$, the Hamilton–Jacobi–Bellman equation of firm $i$'s cost-minimization problem is

$$
0 = D_t w + r p\, D_p w + r\pi\, D_\pi w + \tfrac12\operatorname{tr}\big(\Sigma\Sigma' D_z^2 w\big) + \inf_{a, b \in \mathbb{R}}\Big[(b - a)D_R w + e^{-rt}\big(\pi a + \varrho a^2 - p b + \nu b^2\big)\Big],
$$

where $\Sigma = (\sigma^i_t, 2\varrho h_t\sigma^I_t)'$ is the diffusion vector of the state $(R^i, P)$, and $D_z^2 w$ is the Hessian of $w$ in $(R, p)$.

**Theorem.** At any point where $w$ is differentiable in $R$:

1. the function $f(a, b) = (b - a)D_R w + e^{-rt}(\pi a + \varrho a^2 - p b + \nu b^2)$ is strictly convex, and its unique minimizer is

    $$
    a^\ast = \frac{e^{rt}D_R w - \pi}{2\varrho}, \qquad b^\ast = \frac{p - e^{rt}D_R w}{2\nu};
    $$

2. the minimum value is

    $$
    -e^{-rt}\Big[\dfrac{(e^{rt}D_R w - \pi)^2}{4\varrho} + \dfrac{(p - e^{rt}D_R w)^2}{4\nu}\Big];
    $$

3. hence the HJB equation holds at a point if and only if

    $$
    0 = e^{rt}\big(D_t w + r p\, D_p w + r\pi\, D_\pi w\big) + \frac{e^{rt}}{2}\operatorname{tr}\big(\Sigma\Sigma' D_z^2 w\big) - \frac{(e^{rt}D_R w - \pi)^2}{4\varrho} - \frac{(p - e^{rt}D_R w)^2}{4\nu}.
    $$

**Proof.** Write $X = e^{rt}D_R w$. Then

$$
f(a, b) = e^{-rt}\big[\varrho a^2 - a(X - \pi)\big] + e^{-rt}\big[\nu b^2 - b(p - X)\big],
$$

a sum of a strictly convex quadratic in $a$ and one in $b$, since $\varrho, \nu > 0$. The first is minimized at $a = (X - \pi)/(2\varrho)$ with value $-e^{-rt}(X - \pi)^2/(4\varrho)$, and the second at $b = (p - X)/(2\nu)$ with value $-e^{-rt}(p - X)^2/(4\nu)$. Substituting the minimum and multiplying the equation by $e^{rt} > 0$ gives part 3.

This is the source's Lemma 1, with the minimizers (8).

## Depends on

- [Closed-form value function for abatement and permit trading](closed-form-value-function-for-permit-abatement-and-trading.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; accepted manuscript (LSE Research Online): Appendix A, the HJB equation, the minimizers (8) and Lemma 1, PDF pp. 20–21 of the accepted manuscript.
