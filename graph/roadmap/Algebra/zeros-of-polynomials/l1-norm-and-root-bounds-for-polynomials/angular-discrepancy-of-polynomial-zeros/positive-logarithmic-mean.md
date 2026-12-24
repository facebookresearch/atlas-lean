# The positive logarithmic mean of a monic polynomial

Let $P$ be a monic complex polynomial of degree $N\ge1$ with $a_0=P(0)\ne0$. For $s\ge0$ put $\log^+s=\log(\max\{1,s\})$, including $\log^+0=0$. The **positive logarithmic mean** used for the angular bound is

$$
h(P)=\frac{1}{2\pi}\int_0^{2\pi}\log^+\!\left(\frac{|P(e^{it})|}{\sqrt{|a_0|}}\right)\,dt.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Normalized Haar measure on the additive circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §1, pp. 1–2, notation for the polynomial and definition of $h(P)$. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
- Mathlib: [Real.posLog_eq_log_max_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/PosLog.lean#L113 "Real.posLog_eq_log_max_one") for the convention at nonnegative inputs.
