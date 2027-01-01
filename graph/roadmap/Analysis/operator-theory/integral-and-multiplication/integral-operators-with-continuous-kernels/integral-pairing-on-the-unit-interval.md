# The integral pairing of continuous functions on the unit interval

For $b,f\in C([0,1],\mathbb R)$ let

$$
\langle b,f\rangle=\int_0^1\tilde b(y)\,\tilde f(y)\,dy ,
$$

the [interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with length measure of the product of the [clamped extensions](kernel-extend.md).

1. The integrand is continuous on $\mathbb R$, so the integral exists.
2. $\langle b,f\rangle=\langle f,b\rangle$, and $\langle\cdot,\cdot\rangle$ is linear in each argument: $\langle b,f+g\rangle=\langle b,f\rangle+\langle b,g\rangle$ and $\langle b,cf\rangle=c\langle b,f\rangle$ for $c\in\mathbb R$.
3. $\langle f,f\rangle\ge0$, with equality only for $f=0$.

## Depends on

- [Continuous functions on the unit interval](kernel-space.md)
- [Clamped extension](kernel-extend.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Continuity of the clamped extension](kernel-extend-continuous.md)
- [The clamped extension agrees with the function on $[0, 1]$](kernel-extend-apply-of-mem.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Strict comparison of interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md), for item 3

## Expansion

The proof uses that the clamped extension is linear in the function. No further steps need pages.

## Sources

- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Chapter 6 (not read; unverified), for the Riemann integral of continuous functions, as background.

The statement in this form and its proof are derived here.
