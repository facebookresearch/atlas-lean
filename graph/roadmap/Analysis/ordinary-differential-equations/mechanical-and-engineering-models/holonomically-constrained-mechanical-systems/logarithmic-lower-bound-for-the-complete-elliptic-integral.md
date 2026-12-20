# A logarithmic lower bound for the complete elliptic integral of the first kind

For a real modulus $0<k<1$, put $k'=\sqrt{1-k^2}$. The complete elliptic integral of the first kind

$$
K(k)=\int_0^{\pi/2}\frac{d\varphi}{\sqrt{1-k^2\sin^2\varphi}}
$$

satisfies

$$
K(k)+\log k'\ \ge\ \log 4.
$$

Here $\log$ is the natural logarithm.

## Depends on

- [Real square root](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md) for the substitution $t=\tan\varphi$ below $\pi/2$.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md) on compact subintervals of $0<t<\infty$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) for evaluating the comparison integral.

## Sources

- NIST, *Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§19.2(ii), (19.2.4) and (19.2.8)](https://dlmf.nist.gov/19.2#E8) for the modulus convention and [§19.9(i), (19.9.1)](https://dlmf.nist.gov/19.9#E1) for the lower bound.
