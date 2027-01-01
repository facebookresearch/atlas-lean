# Second quotients after adding a linear factor

Let $P(z)=\sum_{j=0}^m a_j z^j$ be a real polynomial with $m\ge2$ and all
$a_j\ne0$. For $0<\eta<1$ choose $h>0$ satisfying

$$
h\le\eta\min_{1\le j\le m}\left|\frac{a_j}{a_{j-1}}\right|.
$$

Then $Q(z)=(1+hz)P(z)$ has degree $m+1$, all its coefficients are nonzero,
and every nonreal root of $P$ remains a root of $Q$. The second quotients obey

$$
|q_k(Q)|\ge\left(\frac{1-\eta}{1+\eta}\right)^2 |q_k(P)|
\qquad (2\le k\le m),
$$

and the new last quotient satisfies

$$
|q_{m+1}(Q)|\ge\frac{(1-\eta)^2}{\eta(1+\eta)}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Real-rooted polynomials](../is-real-rooted.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Evaluating a product after mapping coefficients](../../../polynomials/reciprocal-0-1-polynomials/littlewood-divisors-with-newman-multiples/evaluation-of-a-product-with-mapped-coefficients.md)

## Expansion

Bound the coefficient $a_j+h a_{j-1}$ on both sides in absolute value.
Treat the constant term and the new leading coefficient separately. Compare
this use of the linear factor with the multiple-root construction on pp. 9–10.

## Sources

Derived by coefficient comparison. For the linear factor in the multiple-root
setting, see Bielenova, Nazarenko and Vishnyakova, arXiv:2207.08108v1, §3, pp. 9–10.
