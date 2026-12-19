# Whole-line integration by parts for integrable products

Integration by parts on the real line needs derivative hypotheses only on the closed support of the other factor.

Let $A$ be a real normed algebra and $u,v,u',v':\mathbb R\to A$. At every point of the closure of $\{x:v(x)\ne 0\}$ assume $u$ has derivative $u'(x)$, and at every point of the closure of $\{x:u(x)\ne 0\}$ assume $v$ has derivative $v'(x)$. If $uv'$, $u'v$ and $uv$ are Lebesgue integrable, then

$$
\int_{\mathbb R}u(x)v'(x)\,dx=-\int_{\mathbb R}u'(x)v(x)\,dx.
$$

Products are pointwise in the displayed order. The integrals use the Bochner convention, with value zero if $A$ is not complete.

## Sources

- Mathlib, [`MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L1385-L1393).
