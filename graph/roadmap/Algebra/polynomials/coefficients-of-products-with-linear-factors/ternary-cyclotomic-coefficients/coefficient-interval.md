# Ternary cyclotomic coefficients through the degree form an integer interval

Let $n=pqr$ for primes $2<p<q<r$. Write $a_n(k)$ for the coefficient of $X^k$ in the cyclotomic polynomial $\Phi_n(X)$ and $\varphi$ for Euler's totient function. Form the set of values

$$
C(n)=\{a_n(k):k\in\mathbb Z,\ 0\le k\le\varphi(n)\}.
$$

Then

$$
C(n)=\{z\in\mathbb Z:\min C(n)\le z\le\max C(n)\}.
$$

The coefficient list includes both endpoints and all intervening positions, even those with zero coefficient. No indices above the degree are used.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Cyclotomic polynomial via primitive roots over the complex numbers](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [The jump bound for ternary cyclotomic polynomials](jump-one.md)
- The discrete intermediate value theorem for integer sequences, `StatMech.Lattice.pvr_discrete_ivt` in `MathlibExt/Combinatorics/SimpleGraph/Lattice/PathVisitsRow.lean`.

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: the distinction between the two coefficient sets on p. 1 and Corollary 1 on p. 2.
