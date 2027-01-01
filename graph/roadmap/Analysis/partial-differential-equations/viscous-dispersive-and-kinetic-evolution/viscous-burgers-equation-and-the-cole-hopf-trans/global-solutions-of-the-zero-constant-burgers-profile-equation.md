# The real solutions on the whole line of the zero-constant viscous Burgers profile equation $2\phi'=-\xi\phi+\phi^2$ are zero and the error-function profiles $\phi_D$ with $|D|\ge1$

Write $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^ze^{-v^2}\,dv=1-\operatorname{erfc}(z)$ for real $z$, and for real $D$ with $|D|\ge1$ put

$$
\phi_D(\xi)=-\frac{2e^{-\xi^2/4}}{\sqrt\pi\,[D+\operatorname{erf}(\xi/2)]}\qquad(\xi\in\mathbb R).
$$

Since $-1<\operatorname{erf}<1$ on $\mathbb R$, the denominator never vanishes when $|D|\ge1$.

**Theorem.** Let $\phi:\mathbb R\to\mathbb R$ be differentiable at every point, with

$$
2\phi'(\xi)=-\xi\phi(\xi)+\phi(\xi)^2\qquad(\xi\in\mathbb R).
$$

Then either $\phi=0$ identically, or $\phi=\phi_D$ for exactly one real $D$ with $|D|\ge1$. Conversely, the zero function and every $\phi_D$ with $|D|\ge1$ are infinitely differentiable on $\mathbb R$ and satisfy this equation. A nonzero solution has no zero on $\mathbb R$.

## Depends on

- [Complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md), for $\operatorname{erf}=1-\operatorname{erfc}$.

## Proof depends on

- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md), for continuity of $\phi$, hence of the coefficient $(\phi(\xi)-\xi)/2$.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md), with $E=\mathbb R$, for uniqueness of the zero solution of $w'=\tfrac12(\phi-\xi)w$.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md), for constancy of a function with zero derivative on each closed interval.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), [Derivative of the real exponential](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md) and [Derivative of an integer power over a normed field](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md), for the derivatives of $e^{-\xi^2/4}$, $\operatorname{erf}(\xi/2)$ and $1/\phi$.
- [Has Deriv At erfc](../../parabolic-equations/heat-equation/fick-diffusion/has-deriv-at-erfc.md) and [Derivative of the complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc-deriv.md), for the derivative of $\operatorname{erf}$.
- [The complementary error function is strictly decreasing](../../parabolic-equations/heat-equation/fick-diffusion/erfc-strict-anti.md) and [The complementary error function vanishes at infinity](../../parabolic-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md), for $\operatorname{erf}<1$.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for the derivative of the integrating-factor product $v(\xi)e^{-\xi^2/4}$.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for the values of $\operatorname{erf}(\xi/2)$ filling $(-1,1)$.
- $\operatorname{erf}$ is odd (plain text).

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
