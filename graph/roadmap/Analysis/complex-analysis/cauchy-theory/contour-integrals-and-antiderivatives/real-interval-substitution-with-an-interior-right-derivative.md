# Real interval substitution with an interior right derivative

Let $a,b\in\mathbb R$, write $I=[\min(a,b),\max(a,b)]$, and let $u,v,g:\mathbb R\to\mathbb R$. Suppose $u$ and $v$ are continuous on $I$, the right derivative of $u$ at each interior point $t$ of $I$ exists and equals $v(t)$, and $g$ is continuous on the image $u(I)$. Then

$$
\int_a^b g(u(t))v(t)\,dt=\int_{u(a)}^{u(b)} g(s)\,ds.
$$

Both integrals are [oriented interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) for Lebesgue measure. Equal endpoints are allowed. No endpoint derivative or monotonicity of $u$ is required.

## Sources

- [Mathlib, `intervalIntegral.integral_comp_mul_deriv''`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L489-L493).
