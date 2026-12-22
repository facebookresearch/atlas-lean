# When a ternary inverse cyclotomic polynomial has extremal height

For $n\ge 1$, let $\Phi_n(X)$ be the monic polynomial with a simple zero at each complex root of unity of order exactly $n$ and no other zeros. The **inverse cyclotomic polynomial** is the quotient

$$
\Psi_n(X)=\frac{X^n-1}{\Phi_n(X)}\in\mathbb Z[X].
$$

Its zeros are precisely the nonprimitive $n$th roots of unity, each with multiplicity one. For a nonzero integer polynomial $f(X)=\sum_{j=0}^d a_jX^j$, its **height** is $h(f)=\max_{0\le j\le d}|a_j|$.

Let $p<q<r$ be odd primes. Then $h(\Psi_{pqr})=p-1$ if and only if both of the following conditions hold:

- There is a single $s\in\{-1,1\}$ such that $q\equiv s\pmod p$ and $r\equiv s\pmod p$.
- $(p-2)r<(p-1)(q-1)$.

If either condition fails, then $h(\Psi_{pqr})<p-1$.

## Depends on

- [Modified cyclotomic polynomial over an integral domain](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial.md), taken over $\mathbb C$ with $n\ge1$, is the cyclotomic polynomial $\Phi_n$ of the statement.
- [The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md) gives $\Phi_n\in\mathbb Z[X]$ monic; with the divisibility below, the quotient $\Psi_n$ has integer coefficients.
- [$X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md) shows that $\Phi_n$ divides $X^n-1$, so $\Psi_n$ is a polynomial.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md) specifies the three indices, and [Congruence modulo an element of an additive commutative monoid](../../../../GroupTheory/group-basics/congruence-modulo.md) gives the integer congruences used with the common residue $s$.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) distinguishes the complex roots of exact order $n$ from the remaining $n$th roots. Moree uses these two sets for $\Phi_n$ and $\Psi_n$ (v1, p. 1).
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) provides the coefficient function, here over $\mathbb Z$, whose maximum absolute value is taken in Moree’s definition of height (v1, p. 3).

## Proof depends on

- [$X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/x-pow-sub-one-eq-prod-cyclotomic.md) gives Moree’s identity (2) (v1, p. 2) and from it his identity (5) (p. 5), $\Psi_{pqr}(X)=\Phi_{pq}(X)\,\Psi_{pq}(X^r)$, on which Theorems 1 and 3 rest.
- Moree’s Theorem 1 (v1, p. 6) bounds the height by $p-1$ using the binary cyclotomic coefficients in Lemma 5 (p. 4), whose description Moree credits to Carlitz, Lam–Leung and Thangadurai.
- Moree’s Theorem 3 (v1, pp. 7–8) forces the two conditions when the bound is attained, and Theorem 4 (pp. 8–9) supplies coefficients of magnitude $p-1$ when the conditions hold.

## Expansion

Formalize Moree’s height criterion for the quotient polynomial, including the strict bound when the conditions fail.

## Sources

- Pieter Moree, [*Inverse cyclotomic polynomials*](https://doi.org/10.1016/j.jnt.2008.10.004), *Journal of Number Theory* **129** (2009), no. 3, 667–680. Locators refer to [arXiv:0709.1570v1, titled *Reciprocal cyclotomic polynomials*](https://arxiv.org/pdf/0709.1570v1): polynomial definitions p. 1; height p. 3; Lemma 5 p. 4; Theorem 1 p. 6; Theorem 2 p. 7; Theorems 3–4 and their proofs pp. 7–9.
