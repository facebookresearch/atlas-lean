# Constant terms in a nontrivial trinomial factorization

Let $p$ be a positive prime, $k\ge2$ and $n>m\ge1$ be integers, and $\epsilon_1,\epsilon_2\in\{-1,1\}$. Suppose that in $\mathbb Q[X]$ there is a factorization

$$
X^n+\epsilon_1 X^m+\epsilon_2 p^k=\prod_{i=1}^{r}g_i(X),\qquad r\ge2,
$$

with every $g_i$ monic and irreducible. Then $|g_i(0)|\ge p$ for every $1\le i\le r$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Monic factors of a monic integer polynomial have integer coefficients](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/monic-factors-of-monic-integer-polynomials.md)
- [Simple roots outside the unit circle for prime-power trinomials](simple-roots-outside-the-unit-circle.md), for the strict bound on root moduli.
- [Nonconstant complex polynomials have a root](../../../zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md), for splitting: after extending coefficients to $\mathbb C$, each factor splits and its root multiset has cardinality equal to its degree, which is positive.
- Standard facts on roots and divisors: the complex roots of a factor are among those of the trinomial, with multiplicity; the constant coefficient of a split monic polynomial of degree $d$ is $(-1)^d$ times the product of its roots; and a natural divisor of $p^k$ is a power $p^j$ with $j\le k$.

## Sources

- Biswajit Koley and A. Satyanarayana Reddy, [*Irreducibility criterion for certain trinomials*](https://malayajournal.org/articles/MJM0S010028.pdf), *Malaya Journal of Matematik* S, no. 1 (2019), 116–119, DOI 10.26637/MJM0S01/0028, Theorem 1.3, p. 116, the convention on factorization over the rationals at the start of p. 117, and the bound on each factor in the proof of Theorem 1.3 on p. 118.
- Mathlib, [`Complex.isAlgClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Polynomial/Basic.lean#L52-L53 "Complex.isAlgClosed") and [`IsAlgClosed.splits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L62-L63 "IsAlgClosed.splits"), for splitting over $\mathbb C$; [`Polynomial.Splits.natDegree_eq_card_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L368-L372 "Polynomial.Splits.natDegree_eq_card_roots"), for the root count with multiplicity.
