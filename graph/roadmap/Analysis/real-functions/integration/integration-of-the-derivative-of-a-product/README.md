# Integration of the derivative of a product

Let $u,v:ℝ→A$ take values in a complete real normed algebra. On the closed interval between $a$ and $b$, suppose they are continuous, with derivatives $u_1,v_1$ on the interior. If both derivative functions are Lebesgue interval integrable between the endpoints, then $∫_a^b(u_1(t)v(t)+u(t)v_1(t))\,dt=u(b)v(b)-u(a)v(a)$. The integral is oriented, and the order of factors in the algebra is retained.

## Idea

Integrating the two product-rule contributions together gives just the endpoint change. Moving one contribution to the other side gives an integration-by-parts formula without commuting factors.

## Statements

- [The interval integral of the product rule](the-interval-integral-of-the-product-rule.md) (`intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt`)
