# Factorization by slopes over the p-adic field

Fix a prime $p$. Let $g\in\mathbb Q[X]$ have positive degree $d$ and nonzero constant term. Take the successive vertices $(x_i,y_i)$, $0\le i\le r$, of the lower polygon on the points $(d-j,v_p(b_j))$ for nonzero coefficients $b_j$ of $X^j$, with $v_p(p)=1$. List them with increasing abscissas and merge collinear edges.

Over $\mathbb Q_p$ there is a factorization $g=g_1\cdots g_r$ in which $\deg g_i=x_i-x_{i-1}$ for $1\le i\le r$. Every root of $g_i$ in an algebraic closure of $\mathbb Q_p$ has valuation

$$
\frac{y_i-y_{i-1}}{x_i-x_{i-1}}
$$

under the unique extension of $v_p$. In particular, all roots of any one irreducible factor over $\mathbb Q_p$ have the same valuation.

## Depends on

- [Valuation polygon of a univariate polynomial](valuation-polygon-of-a-univariate-polynomial.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Newton slopes of a product over a valued field](slopes-of-a-product-over-a-valued-field.md)
- [Root valuations from Newton polygon faces](../../../../NumberTheory/p-adic-numbers/roots-of-p-adic-polynomials/newton-polygon-root-counts.md)

## Expansion

Separate slope factorization over a complete field from extension of the valuation to algebraic elements. Record how to pass from the monic factorization to a polynomial with an arbitrary nonzero leading coefficient.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://backend.univie.ac.at/fileadmin/user_upload/p_kgrc/Valuation_Theory/sud2011c.pdf), §2, Theorem 2.B, p. 3 (author manuscript; publication identified on p. 1). See also [arXiv:1306.0758v1](https://arxiv.org/pdf/1306.0758v1), same locators.
- K. S. Kedlaya, [*Newton polygons*](https://kskedlaya.org/18.787/newton-poly.pdf), MIT 18.787, Fall 2007, §2, Corollary 3, p. 2, and §§3 and 5, Theorem 7 and its application, pp. 3–5 (ordinary polynomials, zero derivation).
