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

- [Integrability of a decaying exponential on a half-line](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md): absolute integrability of $e^{-bx}$ on $(c,\infty)$ for $b>0$.
- [Integral of a decaying exponential on a half-line](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-exponential-on-a-half-line.md): the value of $\int_{(c,\infty)} e^{ax}\,dx$ for $a<0$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): additivity of the Bochner integral.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): homogeneity of the Bochner integral under constant scalar multiplication.
- [Laplace transform of a causal convolution](laplace-transform-of-a-causal-convolution.md): the Laplace transform of a causal convolution as a product of transforms.
- [Continuity of a primitive with a parameter](../../../ordinary-differential-equations/dependence-on-initial-data/continuous-on-primitive-icc-prod.md): joint continuity of a primitive in the upper endpoint and the parameter.
- [Inverse one-sided Laplace transform on continuous functions](../uniqueness-of-laplace-and-mellin-transforms/inverse-one-sided-laplace-transform.md)
- [Uniqueness from a one-sided Laplace transform on a real ray](../uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md)
- [Laplace transform of a Volterra convolution equation](volterra-transform-with-an-eventual-exponential-bound.md)
- [Exponential transform in closed form](../../../../Biology/epidemiology/behavior-and-control/behavioral-feedback-epidemic-models/exp-delay-transform-eq.md): the unit-rate case gives the transform of the forcing $e^{-t}$.

## Expansion

Attach the hyperbolic transform pairs (Lebl, Table 6.1, p. 295).

- The one-sided Laplace transforms of $\sinh t$, $\sinh(\sqrt{2}\,t)$ and $\cosh(\sqrt{2}\,t)$ for real $s>\sqrt{2}$.
- A common exponential bound on $[0,\infty)$ for the kernel, the displayed function $x$ and their convolution.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.3.3, Example 6.3.5, p. 311; §6.1.1, Table 6.1, p. 295 (transform pairs); §6.1.2, Theorem 6.1.3, p. 297 (uniqueness for inversion); §2.1, p. 80 (hyperbolic-function notation).
