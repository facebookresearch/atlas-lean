# Volterra equation with a hyperbolic sine kernel

For $t\geq0$, the integral equation

$$
x(t)=e^{-t}+\int_0^t \sinh(t-u)x(u)\,du
$$

is satisfied for all $t\ge0$ by the function

$$
x(t)=\cosh(\sqrt{2}\,t)-\frac{1}{\sqrt{2}}\sinh(\sqrt{2}\,t).
$$

Here $\cosh z=(e^z+e^{-z})/2$ and $\sinh z=(e^z-e^{-z})/2$ for real $z$.

## Depends on

- [Complex hyperbolic cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)
- [Volterra integral equation with a convolution kernel](volterra-equation-with-a-convolution-kernel.md)
- [Complex hyperbolic sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Inverse one-sided Laplace transform on continuous functions](../uniqueness-of-laplace-and-mellin-transforms/inverse-one-sided-laplace-transform.md)
- [Uniqueness from a one-sided Laplace transform on a real ray](../uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md)
- [Laplace transform of a Volterra convolution equation](volterra-transform-with-an-eventual-exponential-bound.md)
- [Exponential transform in closed form](../../../../Biology/epidemiology/behavior-and-control/behavioral-feedback-epidemic-models/exp-delay-transform-eq.md): the unit-rate case gives the transform of the forcing $e^{-t}$.

## Expansion

Attach the hyperbolic transform pairs (Lebl, Table 6.1, p. 295).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.3.3, Example 6.3.5, p. 311; §6.1.1, Table 6.1, p. 295 (transform pairs); §6.1.2, Theorem 6.1.3, p. 297 (uniqueness for inversion); §2.1, p. 80 (hyperbolic-function notation).
