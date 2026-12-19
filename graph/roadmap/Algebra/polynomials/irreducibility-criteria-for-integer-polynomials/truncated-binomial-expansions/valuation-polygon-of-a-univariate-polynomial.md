# Valuation polygon of a univariate polynomial

Let $K$ be a field with a nonarchimedean absolute value $|\cdot|$, with additive valuation $v=-\log|\cdot|$ on nonzero elements. The logarithm base may be any real number greater than one. For a nonzero polynomial $f(X)=\sum_{j=0}^d b_jX^j$ of degree $d$ over $K$, form the points

$$
(-j,v(b_j))\qquad(0\le j\le d,\ b_j\ne0).
$$

The Newton polygon is the lower boundary of their convex hull, read from left to right. Count a finite slope once for each unit of horizontal length of its edge, taking collinear pieces as one edge. Include the slope $+\infty$ with multiplicity the least $j$ with $b_j\ne0$. A single point has no finite slopes.

For a prime $p$ use $v_p(p)=1$ on $\mathbb Q$ or $\mathbb Q_p$. In the convention for the binomial truncations, shift all horizontal coordinates by $d$, so the point of the leading coefficient has abscissa zero.

## Depends on

- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)

## Sources

- K. S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf), MIT 18.787, Fall 2007, §1, p. 1 (ordinary polynomials, zero derivation).
- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://backend.univie.ac.at/fileadmin/user_upload/p_kgrc/Valuation_Theory/sud2011c.pdf), §2, p. 3, convention with the leading term on the left, and Proposition 2.2, p. 6 (author manuscript; publication identified on p. 1). See also [arXiv:1306.0758v1](https://arxiv.org/pdf/1306.0758v1), same locators.
