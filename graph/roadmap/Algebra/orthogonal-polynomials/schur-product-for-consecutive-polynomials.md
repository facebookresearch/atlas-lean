# Schur’s product for consecutive polynomials in a three-term recurrence

Let $a_j,b_j$ for $j\ge 1$ and $c_j$ for $j\ge 2$ be complex numbers. Suppose all $a_j$ and $c_j$ are nonzero. Set $p_0=1$, $p_1=a_1X+b_1$ and

$$
p_j=(a_jX+b_j)p_{j-1}-c_jp_{j-2}\qquad(j\ge 2).
$$

For $n\ge 1$ let $x_1,\ldots,x_n$ be the roots of $p_n$ in $\mathbb C$, repeated with their multiplicities. Then

$$
\prod_{i=1}^n p_{n-1}(x_i)=(-1)^{n(n-1)/2}
\left(\prod_{j=1}^n a_j^{n-2j+1}\right)\left(\prod_{j=2}^n c_j^{j-1}\right).
$$

The exponents of $a_j$ are integers and the second product is one for $n=1$.

## Depends on

- [Polynomials in one variable over a semiring](../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../zeros-of-polynomials/card-roots-le-degree.md)

## Proof depends on

- [Field theory reading route](../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for algebraic closedness of the complex numbers.
- [Four criteria for an algebraically closed field](../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md)
- [A resultant by evaluation at the roots of the first polynomial](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-by-evaluation-at-the-roots.md)
- [Swapping the arguments and sizes of a resultant](../polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/swapping-the-resultant-arguments.md)

## Sources

- Jemal Gishe and Mourad E. H. Ismail, [*Resultants of Chebyshev Polynomials*](https://doi.org/10.4171/ZAA/1368), *Zeitschrift für Analysis und ihre Anwendungen* **27** (2008), no. 4, 499–508, Theorem 1.1, (1.2)–(1.3), p. 500, attributed there to I. Schur.
