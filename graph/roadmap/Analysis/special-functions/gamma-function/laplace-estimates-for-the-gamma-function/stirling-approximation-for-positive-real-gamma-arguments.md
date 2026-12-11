# Stirling approximation for positive real gamma arguments

For positive real $t$, let $\Gamma(t)=\int_0^\infty e^{-x}x^{t-1}\,dx$. As $t\to+\infty$ through the reals,

$$
\Gamma(t)=\sqrt{\frac{2\pi}{t}}\left(\frac{t}{e}\right)^t\left(1+O(t^{-1/5})\right).
$$

Here $O(t^{-1/5})$ denotes an error bounded in absolute value by $C t^{-1/5}$ for some fixed $C$ and all sufficiently large positive $t$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the displayed integrals use the real parameter.
- [Real power of a real number](../../elementary-transcendental-functions/real-powers/rpow.md): the bases of the real powers are positive.
- [Real square root](../../elementary-transcendental-functions/real-square-root/sqrt.md): the leading coefficient uses the nonnegative square root.

## Proof depends on

- [Laplace integral representation of the scaled gamma function](laplace-integral-representation-of-the-scaled-gamma-function.md): use the scaled integral with phase minimum at one.
- [Left tail of the scaled gamma integral](left-tail-of-the-scaled-gamma-integral.md): the part below $1/2$ is of order $1/t$.
- [Gaussian main term of the scaled gamma integral](gaussian-main-term-of-the-scaled-gamma-integral.md): the interval containing the minimum supplies the leading term and its relative error.

## Expansion

Attach the upper-tail estimate on $[2,\infty)$ named in the proof of Theorem 39 (§17.4, p. 70).

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=70), MAT 205A, revision of May 14, 2020, §17.4, Theorem 39, printed p. 67, with the conclusion of the proof on p. 70.
