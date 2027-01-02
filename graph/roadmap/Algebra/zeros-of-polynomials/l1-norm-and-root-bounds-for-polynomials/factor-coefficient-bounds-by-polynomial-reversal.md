# Bounding the coefficients of a polynomial factor by reversal

Let $f(X)=\sum_{j=0}^{d}a_jX^j$ be a complex polynomial of degree $d$ with $a_0\ne0$. Let $g(X)=\sum_{i=0}^{\delta}b_iX^i$ be a factor of $f$ in $\mathbb C[X]$ of degree $\delta$. Assume both $|b_\delta|\le |a_d|$ and $|b_0|\le |a_0|$.

Write $f^{\mathrm{rev}}(X)=X^d f(1/X)=\sum_{j=0}^d a_{d-j}X^j$. Let $\rho$ and $R$ be nonnegative real numbers such that every root of $f$ has modulus at most $\rho$ and every root of $f^{\mathrm{rev}}$ has modulus at most $R$. For each $0\le i\le\delta$,

$$
|b_i|\le \binom{\delta}{i}\min\!\left\{|a_d|\rho^{\delta-i},\;|a_0|R^i\right\}.
$$

The smaller bound is chosen separately for each coefficient, not once for the whole factor.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$. The factor condition means $f=gh$ for some $h\in\mathbb C[X]$.
- [Modulus of a complex number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the coefficients and the two sets of roots.
- [Reciprocal polynomial](../../polynomials/reciprocal-0-1-polynomials/is-reciprocal-poly.md) introduces coefficient reversal over $\mathbb Z$; the same operation is used here over $\mathbb C$, without requiring $f$ to equal its reversal.

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **2. Splitting fields and algebraic closures (core)**, for the fundamental theorem of algebra: the complex factor $g$ splits into linear factors.
- [Coefficients of a product of affine linear polynomials](../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md), for the subset expansion of the split factor. Abbott, arXiv v1, §3.1, p. 5, bounds its coefficients by those of $|a_d|(X+\rho)^\delta$.
- Abbott, arXiv v1, “The Reversal Trick”, p. 5: reversal preserves products and exchanges coefficient $i$ of a degree-$\delta$ factor with coefficient $\delta-i$ of its reversal. The second comparison polynomial in §3.1 is $|a_0|(RX+1)^\delta$.
- [Forward binomial bound for a polynomial factor coefficient](forward-binomial-bound-for-a-factor-coefficient.md)
- [Reversed binomial bound for a polynomial factor coefficient](reversed-binomial-bound-for-a-factor-coefficient.md)

## Related results

- [Binomial bound on coefficients of a product of affine polynomials](../../polynomials/coefficients-of-products-with-linear-factors/abs-prod-c-add-x-mul-c-coeff-le-choose.md) treats integer affine factors whose coefficients have absolute value at most one; it does not use reversal.

- [Root bound by the L1 norm](aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md) gives a modulus bound for roots of a monic polynomial; the coefficient estimate above takes root bounds as inputs.
- [Cauchy radius of a scalar polynomial](https://github.com/facebookresearch/atlas-lean/blob/15bcf77cbd59ccf48e53de0923ea1c2db1868f39/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/cauchy-radii-and-polynomial-multipliers/scalar-cauchy-radius.md) defines another radius from coefficient moduli. The reversal estimate does not prescribe a method for choosing the radii.

## Sources

- The reversal refinement as stated in John Abbott, [*Bounds on factors in $\mathbb Z[x]$*](https://doi.org/10.1016/j.jsc.2012.09.004), *Journal of Symbolic Computation* **50** (2013), 532–563. Locators refer to [arXiv:0904.3057v1](https://arxiv.org/pdf/0904.3057v1): §2, p. 3, for reversal; pp. 4–5 for the scaling hypothesis; §3.1, p. 5, for the unnumbered coefficient bound using reversal.
