# Integration by parts with derivatives only in the interior

Let $A$ be a complete normed algebra over $\mathbb R$, and let $a,b\in\mathbb R$. Suppose $u,v:\mathbb R\to A$ are continuous on the closed interval with endpoints $a,b$. Let $p,q:\mathbb R\to A$ be Lebesgue integrable on that interval, with $u'(t)=p(t)$ and $v'(t)=q(t)$ at every interior point $t$. Then

$$
\int_a^b u(t)q(t)\,dt
=u(b)v(b)-u(a)v(a)-\int_a^b p(t)v(t)\,dt.
$$

The products keep the indicated order even if multiplication in $A$ is noncommutative. Both integrals change sign when the endpoints are exchanged and vanish when $a=b$. The values of $p$ and $q$ at the endpoints are unrestricted.

## Sources

- Mathlib, [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L108-L117).
