# $X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$

For every integer $n \ge 1$,

$$X^n - 1 = \prod_{d \mid n} \Phi_d(X)$$

in $\mathbb{C}[X]$, where $d$ runs over the positive divisors of $n$ and $\Phi_d$ is the
[$d$-th cyclotomic polynomial](cyclotomic-polynomial.md).

## Depends on

- [Cyclotomic polynomial](cyclotomic-polynomial.md)

## Proof depends on

- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), for the order $d$ of an $n$-th root of unity
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for $d \mid n$

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 65: the identity $X^n - 1 = \prod_{d \mid n} \Phi_d(X)$, with the
  reason that each $n$-th root of $1$ is a primitive $d$-th root of $1$ for exactly one positive divisor $d$ of $n$.
- Keith Conrad, *Cyclotomic extensions*, expository notes,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §5, p. 9, identity (1).
