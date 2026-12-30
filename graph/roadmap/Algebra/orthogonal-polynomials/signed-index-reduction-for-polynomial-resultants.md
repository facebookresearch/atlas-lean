# Signed index reduction for Fibonacci and Lucas resultants

In $\mathbb Q[x]$ put $F_0=0$, $F_1=1$, $L_0=2$ and $L_1=x$. Both sequences satisfy
$P_{j+2}=xP_{j+1}+P_j$ for $j\ge 0$. Choose each of $P,Q$ independently from $F,L$.
Write $\operatorname{Res}$ for the signed Sylvester resultant at the actual degrees,
using degree zero for the zero polynomial.

For positive integers $s,q$ and an integer $0\le r\le s$,

$$
\operatorname{Res}(P_s,Q_{2qs+r})=\operatorname{Res}(P_s,Q_r).
$$

For $1\le r\le s$ the reflected index instead gives the reversed order:

$$
\operatorname{Res}(P_s,Q_{2qs-r})=\operatorname{Res}(Q_r,P_s).
$$

At $r=0$ the first formula uses $F_0=0$ or $L_0=2$. In particular a constant first
argument $F_1=1$ and second argument $F_0$ give the empty determinant, equal to $1$.

## Depends on

- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), with recurrence coefficients $x,1$ and the two initial pairs above, viewed over $\mathbb Q$.
- [Resultant as a Sylvester determinant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Binet's formula for Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/fib-binet.md)
- [Binet's formula for Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/lucas-binet.md)
- [Product of the characteristic roots](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/root-mul-other.md)
- [The resultant as a product of evaluations](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md), over $\mathbb C$.
- [Interchanging the polynomials in a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-polynomials-in-a-resultant.md)

## Expansion

Separate the shift by $2s$ at a root of $P_s$ from the reflection of the remaining index.
Account for coincident characteristic roots, the sign in the product of evaluations, and
the degree-zero cases.

## Sources

The reduction is derived here. The [recurrence conventions](README.md#fibonacci-and-lucas-resultants)
fix the two sequences. Mathlib's `Polynomial.resultant_map_map` in
`Mathlib/RingTheory/Polynomial/Resultant/Basic.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
gives compatibility with extension of coefficients.
