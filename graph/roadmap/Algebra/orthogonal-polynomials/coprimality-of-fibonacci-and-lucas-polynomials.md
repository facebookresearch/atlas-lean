# Coprimality of Fibonacci and Lucas polynomials

In $\mathbb Q[x]$ let $F_0=0$, $F_1=1$, $L_0=2$ and $L_1=x$. Both sequences satisfy
$P_{j+2}=xP_{j+1}+P_j$ for $j\ge 0$. For a positive integer $k$, write $\nu_2(k)$ for
the largest nonnegative integer $e$ with $2^e\mid k$.

For positive integers $m,n$, the following tests use the monic polynomial gcd on the left
and the ordinary integer gcd on the right:

$$
\begin{aligned}
\gcd(F_m,F_n)=1 &\iff \gcd(m,n)=1,\\
\gcd(L_m,L_n)=1 &\iff \nu_2(m)\ne\nu_2(n),\\
\gcd(L_n,F_m)=1 &\iff \nu_2(n)\ge\nu_2(m).
\end{aligned}
$$

Thus in the mixed test it matters which index belongs to the Fibonacci polynomial.
The constant $F_1=1$ is coprime to every polynomial.

## Depends on

- [Polynomials in one variable](../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with coefficients $x,1$ and the two initial pairs above, viewed over $\mathbb Q$.
- [The $p$-adic valuation of an integer](../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), at $p=2$.

## Proof depends on

- [Binet's formula for Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/fib-binet.md)
- [Binet's formula for Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/lucas-binet.md)
- [Product of the characteristic roots](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/root-mul-other.md)

## Sources

- [Fibonacci and Lucas resultant tables](README.md#fibonacci-and-lucas-resultants), the zero cases expressed as coprimality tests.
- Mathlib, `Polynomial.resultant_eq_zero_iff` in `Mathlib/RingTheory/Polynomial/Resultant/Basic.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the equivalence between a zero resultant and failure of coprimality when the two polynomials are not both zero.
