# Ordinary generating function of an unlabelled cycle class

Let $X$ be a combinatorial class with no size-zero objects and let $F(t)=\sum_{n\ge0}|X_n|t^n$ be its counting series in $\mathbb Q[[t]]$. The cycle construction on such classes is admissible. Its counting series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\log\!\left((1-F(t^r))^{-1}\right),$$

where $\varphi$ is Euler’s totient function and the logarithm is expanded formally at the unit series.

## Expansion

Separate nonempty lists by their shortest repeating block, marking length as well as size. Use Möbius inversion to extract the lists whose shortest block is the entire list. At a fixed size $n$, work over the finite alphabet of objects of size at most $n$. Each primitive cycle of length $r$ has $r$ distinct rotations, so division by length yields the formal logarithm in its generating function. Power substitution then counts repetitions of the primitive cycles. In the totient-weighted divisor sum, take the function being summed to be $\mu$ and divide by $r$; this gives $\sum_{d\mid r}\mu(d)/d=\varphi(r)/r$. Finally set the length marker to one.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)

## Proof depends on

- [Ordinary generating function of a sequence class](sequence-generating-function.md)
- [Möbius inversion formula for divisor sums](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Size of a tuple rotation orbit](../../../necklaces-over-a-group-with-identity-product/ncard-tuple-rotation-orbit-eq-minimal-pe.md)
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27 and 30 (cycle rule), and Appendix A.4, Eq. (10), p. 730](https://ac.cs.princeton.edu/home/AC.pdf).
