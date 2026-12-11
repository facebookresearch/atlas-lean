# Matching exponential modes at the two strip boundaries

At a nonzero tangential frequency $\xi$ put $k=|\xi|$. Let $G$ and $H$ be the transformed boundary values at this frequency. A solution of $U''-k^2U=0$ in the height variable has the form $U(y)=A e^{-ky}+B e^{ky}$. Imposing $U(0)=G$ and $U(b)=H$ determines both amplitudes:

$$A=\frac{e^{kb}G-H}{2\sinh(kb)},\qquad B=\frac{H-e^{-kb}G}{2\sinh(kb)},\qquad \sinh t=\frac{e^t-e^{-t}}2.$$

Neither exponential is discarded: the vertical interval is finite and there are two boundary values.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)
- [Exp Solution](../../../ordinary-differential-equations/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): applied to the real and imaginary parts of the height state $(U,U^{\prime})$, uniqueness identifies a pair of exponentials with the solution having the prescribed initial value and derivative.

## Expansion

Attach the passage from the tangential second derivative to the height equation (5.3.15), using Theorem 5.2.3(iii), pp. 185–186, 200, 202.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.5, p. 202, (5.3.17) as used in the strip, (5.3.29)–(5.3.30) and the subsequent coefficient display; transformed equation (5.3.15), p. 200.
