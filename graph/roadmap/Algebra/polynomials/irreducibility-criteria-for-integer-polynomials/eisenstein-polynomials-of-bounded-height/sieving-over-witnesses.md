# Möbius inclusion–exclusion counts each polynomial once

Let $d\ge2$ and $H\ge1$ be integers. With $\mu$ the Möbius function, the two height-box counts are given by finite sums:

$$E_d(H)=-\sum_{s=2}^{H}\mu(s)\,\#\mathcal G_d(s,H),\qquad F_d(H)=-\sum_{s=2}^{H}\mu(s)\,\#\mathcal H_d(s,H).$$

The sums start at $2$, not $1$. The nonzero terms use squarefree moduli: the divisibility and coprimality conditions then encode the simultaneous prime witnesses. Inclusion–exclusion counts the union of the prime conditions rather than their disjoint union.

## Depends on

- [The two coefficient boxes for counting Eisenstein polynomials](coefficient-boxes.md)
- [Divisibility classes for the coefficient sieve](divisibility-classes.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Divisibility classes for the coefficient sieve](divisibility-classes.md)

## Expansion

The counting step needs the correspondence between a set of distinct Eisenstein primes and their squarefree product. A prime witness forces a nonzero constant coefficient, so the product of its distinct witnesses is bounded by the height.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §4, first displayed identity, p. 6, and §5, first displayed identity, p. 7, with the classes from §3.
