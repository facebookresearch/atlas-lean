# Ordinary generating function of an unlabelled cycle class

Let $X$ be a combinatorial class with no size-zero objects and let $F(t)=\sum_{n\ge0}|X_n|t^n$ be its counting series in $\mathbb Q[[t]]$. The cycle construction on such classes is admissible. Its counting series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\log\!\left((1-F(t^r))^{-1}\right),$$

where $\varphi$ is Euler’s totient function and the logarithm is expanded formally at the unit series.

## Expansion

A good expansion breaks this rule into the steps of the source's proof (Appendix A.4, pp. 729–730), each on its own page.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Ordinary generating function of a sequence class](sequence-generating-function.md)
- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Size of a tuple rotation orbit](../../../necklaces-over-a-group-with-identity-product/ncard-tuple-rotation-orbit-eq-minimal-pe.md)
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27 and 30 (cycle rule), and Appendix A.4, Eq. (10), p. 730](https://ac.cs.princeton.edu/home/AC.pdf).
