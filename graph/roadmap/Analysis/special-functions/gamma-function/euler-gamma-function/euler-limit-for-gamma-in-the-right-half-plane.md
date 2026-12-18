# Euler’s limit for gamma in the right half-plane

For $\operatorname{Re}s>0$, let $\Gamma(s)=\int_0^\infty e^{-x}x^{s-1}\,dx$. Then

$$
\Gamma(s)=\lim_{n\to\infty}\frac{n!\,n^{s}}{s(s+1)\cdots(s+n)},
\qquad n^s=\exp(s\log n).
$$

Here $n$ runs through the positive integers.

## Depends on

- [Real logarithm](../../elementary-transcendental-functions/exponential-and-logarithmic-functions/real-logarithm/log.md): the exponent uses the real logarithm of a positive integer.

## Proof depends on

- [Finite integral approximation to the gamma function](finite-integral-approximation-to-the-gamma-function.md): the finite integrals tend to the gamma integral.
- [Finite product evaluation of the gamma approximants](finite-product-evaluation-of-the-gamma-approximants.md): each integral equals the stated finite product quotient.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=46), MAT 205A, revision of May 14, 2020, §14, Corollary 10, printed p. 43, following Lemmas 6–7, pp. 42–43.
