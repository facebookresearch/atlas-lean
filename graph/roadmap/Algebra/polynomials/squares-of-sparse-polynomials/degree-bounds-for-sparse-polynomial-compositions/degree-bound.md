# A degree bound from the number of nonconstant terms in a composite polynomial

Let $k$ be a field of characteristic zero and let $f,g,h\in k[x]$ satisfy $f(x)=g(h(x))$. Let $\ell>0$ be the number of positive exponents in $f$ with nonzero coefficient; the constant term does not count. Suppose that $h(x)$ cannot be written as $ax^m+b$ with $a,b\in k$ and an integer $m\ge 1$. Then

$$
\deg f+\ell-1\ \le\ 2\ell(\ell-1)\deg h.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), here over $k$, for the finitely supported coefficients.
- [Substitution of one univariate polynomial into another](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md), for $g(h(x))$.
- [Field](../../../rings-and-fields/field.md), for $k$.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.

## Proof depends on

- Zannier works over an algebraic closure without loss of generality (p. 159). The reductions at the start of §3 (pp. 161–162) reduce to an inner polynomial that is not a polynomial in $x^n$ for any $n>1$, then to an indecomposable one.
- Zannier, Lemmas 1–2 and the corollary to Lemma 1 (pp. 159–160), for the multiplicity bound of Hajós, its affine-symmetry consequence, and the bound on the least positive exponent of a composite.
- Zannier, Lemma 3 (pp. 160–161), for a distinct conjugate $y$ of $x$ over $k(h(x))$, its degree and genus bounds and the common simple poles of $x$ and $y$. [Elements of least positive height generate their intermediate field](../../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/minimum-height.md) supplies the Lüroth generator for the field intersection in §3 (pp. 162–163).
- Zannier, Lemma 4 (p. 161), the function-field bound deduced there from Brownawell–Masser: §3 applies it to a minimal vanishing subsum of $f(x)-f(y)$ containing the term of largest degree in $x$. The estimates on the zeros, poles and genus give the degree inequality on pp. 163–164.

## Expansion

Follow the two cases for the intermediate field in §3, keeping track of the least exponent in the selected subsum as well as the largest exponent of $f$.

## Related results

- [Schinzel's theorem on squares of sparse polynomials](../conjecture-holds.md), which controls the number of terms in a polynomial from the sparsity of its square rather than bounding the degree of a composite.

## Sources

- Umberto Zannier, [*On the number of terms of a composite polynomial*](https://doi.org/10.4064/aa127-2-5), *Acta Arithmetica* **127** (2007), no. 2, 157–167. [Journal article](https://www.impan.pl/shop/publication/transaction/download/product/83902?download.pdf): Theorem 1, p. 157; field convention and auxiliary lemmas, pp. 159–161; proof of Theorem 1, §3, pp. 161–164.
