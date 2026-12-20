# The interval integral of the product rule

Let $u,v:ℝ→A$ take values in a complete real normed algebra. On the closed interval between $a$ and $b$, suppose they are continuous, with derivatives $u_1,v_1$ on the interior. If both derivative functions are Lebesgue interval integrable between the endpoints, then $∫_a^b(u_1(t)v(t)+u(t)v_1(t))\,dt=u(b)v(b)-u(a)v(a)$. The integral is oriented, and the order of factors in the algebra is retained.

Source: Mathlib, [`intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L59 "intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt").
