# Volterra equation with a hyperbolic sine kernel

For $t\geq0$, the integral equation

$$
x(t)=e^{-t}+\int_0^t \sinh(t-u)x(u)\,du
$$

has the solution

$$
x(t)=\cosh(\sqrt{2}\,t)-\frac{1}{\sqrt{2}}\sinh(\sqrt{2}\,t).
$$

Here $\cosh z=(e^z+e^{-z})/2$ and $\sinh z=(e^z-e^{-z})/2$ for real $z$.

## Depends on

- [Volterra integral equation with a convolution kernel](volterra-equation-with-a-convolution-kernel.md)
- [Real Exp Solution](../../../ordinary-differential-equations/stability-of-linear-systems/instability-of-linear-delay-equations/real-exp-solution.md): the real exponential functions in the forcing and the hyperbolic functions.
- [Real square root](../../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Laplace transform of a Volterra convolution equation](laplace-transform-of-a-volterra-equation.md)
- [Exponential transform in closed form](../../../../Biology/epidemiology/behavior-and-control/behavioral-feedback-epidemic-models/exp-delay-transform-eq.md): the unit-rate case gives the transform of the forcing $e^{-t}$.

## Expansion

Attach the hyperbolic transform pairs (Lebl, Table 6.1, p. 295) and the one-sided uniqueness theorem for continuous functions of exponential order (Theorem 6.1.3, p. 297) used to invert the transform in Example 6.3.5 (p. 311).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.3.3, Example 6.3.5, p. 311; §6.1.1, Table 6.1, p. 295 (transform pairs); §6.1.2, Theorem 6.1.3, p. 297 (uniqueness for inversion); §2.1, p. 80 (hyperbolic-function notation).
