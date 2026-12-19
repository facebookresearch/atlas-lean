# Hyperbolic cosine profile of a stationary chain

Let $y$ be a regular $C^2$ constrained extremum for the uniform hanging-chain energy with two fixed anchors and prescribed graph length on $[0,b]$, $b>0$. Regular means that some fixed-end variation has nonzero length derivative. With the normalized length multiplier $\lambda$, the stationary profile has the form

$$y(x)=\lambda+a\cosh\!\left(\frac{x-c}{a}\right),\qquad 0\le x\le b,$$

for real $c$ and nonzero real $a$. Here $\cosh t=(e^t+e^{-t})/2$. The constants are subject to the endpoint heights and the length constraint. The formula classifies the shape required by stationarity; it does not assert that every member minimizes energy.

## Depends on

- [Energy and length of a hanging chain graph](energy-and-length-of-a-hanging-chain-graph.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the real exponential in the definition of $\cosh$.

## Proof depends on

- [First integral for a length-constrained chain](first-integral-for-a-length-constrained-chain.md): on an interval where the slope does not vanish, the conserved ratio gives $|a y'|=\sqrt{(y-\lambda)^2-a^2}$, the separated equation used in the example.
- [Euler–Lagrange equation](../euler-lagrange-equation.md): writing $v=y'$, the augmented Euler–Lagrange equation simplifies to $(y-\lambda)v'=1+v^2$. In particular $y-\lambda$ never vanishes in the interior, hence $a\ne0$.
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): using that equation and the first integral, the derivative of $\operatorname{arsinh}(v)-x/a$ vanishes on $(0,b)$, including at $v=0$. Thus $\operatorname{arsinh}(v)=(x-c)/a$. Substitution into the first integral gives the profile throughout, with the endpoint values following by continuity.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): restricting to real arguments gives the derivatives of the exponential expressions for $\sinh$ and $\cosh$ in the hyperbolic substitution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=315), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.3, Example 10.2.2, final profile on p. 305, with the fixed-length energy and regularity condition on p. 304; the Euler–Lagrange equation is (10.1.9), p. 298. Ivrii obtains the displayed profile by separation of variables. The verification using the full Euler equation and the inverse hyperbolic sine at a horizontal tangent is independent.
