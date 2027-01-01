# Interval substitution with a nonnegative derivative

Let $c,d\in\mathbb R$, put $I=[\min(c,d),\max(c,d)]$, and let $\tau,v,g:\mathbb R\to\mathbb R$. Suppose $\tau$ is continuous on $I$ and has derivative $v(u)\ge 0$ at every point $u$ in the interior of $I$. Then

$$
\int_c^d g(\tau(u))\,v(u)\,du=\int_{\tau(c)}^{\tau(d)} g(t)\,dt.
$$

The integrals are oriented Lebesgue integrals, with value zero for a nonintegrable integrand or equal endpoints. No derivative at the endpoints or integrability hypothesis on $g$ is required.

## Sources

- Mathlib, [`intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L519 "intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg").
