# The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients

For every integer $n \ge 1$, the $n$-th cyclotomic polynomial $\Phi_n$ is monic of
degree $\varphi(n)$, where $\varphi$ is [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md),
and all of its coefficients are integers: $\Phi_n \in \mathbb{Z}[X]$.

## Depends on

- [Modified cyclotomic polynomial over an integral domain](cyclotomic-polynomial.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [$e^{2\pi i/n}$ is a primitive n-th root of unity](../../../../LinearAlgebra/special-matrices/circulant-matrices/the-fourier-matrix/zeta-is-primitive-root.md), whose powers form the cyclic group of all $n$-th roots of unity in $\mathbb C$.
- [Elements of a given order in a finite cyclic group](../../../../GroupTheory/orders-and-spectra/counts-of-elements-of-each-order/cyclic-order-count.md), applied to order $n$: the product defining $\Phi_n$ has one linear factor for each of the $\varphi(n)$ generators.
- [$X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$](x-pow-sub-one-eq-prod-cyclotomic.md), so that $\Phi_n$ is a monic factor of $X^n - 1$ in $\mathbb{Q}[X]$
- [Monic factors of a monic integer polynomial have integer coefficients](monic-factors-of-monic-integer-polynomials.md)

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 65: $\Phi_n$ has degree $\varphi(n)$, and the cyclotomic
  polynomials lie in $\mathbb{Z}[X]$ by Proposition 1.14, as monic factors of $X^n - 1$ in $\mathbb{Q}[X]$.
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §5, p. 9 (degree and monicity)
  and Theorem 5.2 ($\Phi_n(T) \in \mathbb{Z}[T]$ for all $n \ge 1$).
