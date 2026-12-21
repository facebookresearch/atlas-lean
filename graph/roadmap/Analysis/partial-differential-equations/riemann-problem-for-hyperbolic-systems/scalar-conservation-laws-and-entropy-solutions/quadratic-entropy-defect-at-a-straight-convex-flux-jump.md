# Quadratic entropy defect at a straight jump for a convex flux

Let $F\in C^2(\mathbb R)$ satisfy $F''>0$. For distinct left and right states $a,b$, let $u$ equal $a$ on $x<st$ and $b$ on $x>st$, with $t>0$ and $s=(F(b)-F(a))/(b-a)$. This step solves $u_t+\partial_x F(u)=0$ weakly. Put $\eta(v)=v^2/2$ and choose a primitive $q$ with $q'(v)=vF'(v)$.

For a smooth solution, multiplying the equation by $u$ gives a second conservation law. For the moving step its left side is instead the distribution

$$\partial_t\eta(u)+\partial_x q(u)=K(a,b)\,\delta(x-st),\qquad K(a,b)=q(b)-q(a)-\frac{a+b}{2}\big(F(b)-F(a)\big).$$

The front distribution acts on a test $\varphi$ by $\int_0^\infty\varphi(t,st)\,dt$. Its coefficient is strictly negative for a decreasing jump and strictly positive for an increasing jump. Thus the quadratic entropy equality fails for both, while the inequality $\partial_t\eta(u)+\partial_x q(u)\le0$ selects the decreasing jump.

## Depends on

- [Moving step function](../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/moving-step.md): the value assigned on the front does not affect testing.
- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md): test the conservation law in one space dimension; tests supported at positive times isolate the front from the initial trace.

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md): the chosen speed cancels the jump defect for the original density and flux.
- [Weak residual of a moving step](../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/weak-residual-moving-step.md): the same integration on the two half-planes yields $[q]-s[\eta]$ for the distributional derivative, the negative of the residual integrated against derivatives of the test. This calculation uses the two values on each side without dividing by $[\eta]$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): write $m=(a+b)/2$, $h=(b-a)/2$. The function $h\mapsto K(m-h,m+h)$ vanishes at zero and has derivative $h\big(F'(m+h)-F'(m-h)\big)$, strictly positive for $h\ne0$ by strict increase of the flux derivative. This gives the sign for either ordering of the states.

## Related topics

- [Entropy production at the Rankine–Hugoniot speed](../../../../Physics/fluid-mechanics/compressible-flow-and-shock-waves/scalar-shocks-jump-relations-for-one-dimensional/burgers-entropy-production-mean.md): for the quadratic Burgers flux the coefficient is a cubic in the jump; this special formula does not hold for arbitrary strictly convex fluxes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=363), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.4), p. 350, the jump speed (12.1.8), p. 352, and Remark 12.1.2, (12.1.9)–(12.1.12), p. 353. The sign is posed as an exercise in Exercise 12.1.1, p. 353, and is proved on this page; the nonpositive entropy inequality is (12.1.13), p. 354.
