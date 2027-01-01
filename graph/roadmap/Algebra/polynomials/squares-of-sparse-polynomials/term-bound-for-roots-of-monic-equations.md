# Sparsity of polynomial roots of monic equations

For every pair of positive integers $d,\ell$ there is a bound $B(d,\ell)\in\mathbb N$ with the following property. Let $f\in\mathbb C[x,y]$ have degree $d$ in $y$ and leading $y$-coefficient $1\in\mathbb C[x]$. Write

$$ f(x,y)=\sum_{a\in S} A_a(y)x^a, $$

where $S$ is a finite set of nonnegative integers and each $A_a\in\mathbb C[y]$ is nonzero. Suppose $|S|=\ell$. If $g\in\mathbb C[x]$ satisfies $f(x,g(x))=0$ as a polynomial identity, then $g$ has at most $B(d,\ell)$ nonzero coefficients.

Thus $\ell$ counts distinct exponents of $x$: several monomials with the same $x$-exponent contribute only once. The bound does not depend on the exponents in $S$ or on the coefficients of $f$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the coefficients of $g$ and for regarding $f$ as a polynomial in either variable over the other polynomial ring.
- [Newton support](../newton-polygon/newton-support.md), whose projection onto the $x$-exponents is $S$.
- [Evaluation of a regular function at a point](../polynomial-maps-between-affine-spaces/aeval.md), with $(x,g(x))$ a point over $\mathbb C[x]$.
- [A term bound for polynomial roots after monomial specialization](term-bound-after-monomial-specialization.md), for the term bound after encoding the positive exponents by separate variables.

## Proof depends on

- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md), for substitution of powers of $x$ for auxiliary variables.
- Monicity in $y$ puts the term $y^d$ in the coefficient of $x^0$. Every coefficient of a positive power of $x$ has degree less than $d$ in $y$.

## Related results

- [Schinzel's theorem on squares of sparse polynomials](conjecture-holds.md) treats the square case $f(x,y)=y^2-h(x)$ rather than an arbitrary monic equation.

## Sources

- Clemens Fuchs, Vincenzo Mantova and Umberto Zannier, [*On fewnomials, integral points and a toric version of Bertini's theorem*](https://arxiv.org/pdf/1412.4548v3), arXiv:1412.4548v3 (10 January 2017), §1.1, Theorem 1.1, the monomial substitution discussion and Theorem 1.2, p. 2. The [arXiv listing](https://arxiv.org/abs/1412.4548v3) gives the journal reference, *J. Amer. Math. Soc.* **31** (2018), 107–134.
- [Journal edition](https://doi.org/10.1090/jams/878), *Journal of the American Mathematical Society* **31** (2018), 107–134 (not read; unverified).
