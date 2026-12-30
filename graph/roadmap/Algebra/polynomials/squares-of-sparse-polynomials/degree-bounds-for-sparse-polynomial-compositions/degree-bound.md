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

Places in Zannier's article are given in parentheses.

- [Algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md) and [Complete functional decomposition over a coefficient field](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/complete.md), for the reduction to an algebraically closed field (p. 159) and to an indecomposable inner polynomial that is not a polynomial in $x^n$ for any $n>1$ (§3, pp. 161–162)
- [The least positive exponent of a sparse composite polynomial](least-positive-exponent-of-a-composite.md) (Lemmas 1–2 and the corollary to Lemma 1, pp. 159–160)
- [Conjugates of the variable over an indecomposable inner polynomial](conjugates-of-the-variable-over-an-inner-polynomial.md), for a conjugate $y$ of $x$ over $k(h(x))$ and the degree of a power of $x$ in $k(x,y)$ (Lemma 3, pp. 160–161; §3, pp. 162–163)
- [Brownawell–Masser bound for a minimal vanishing sum](../sparse-rational-compositions/function-field-unit-bound.md), for a minimal vanishing subsum of $f(x)-f(y)$ that contains the term of largest degree in $x$ (Lemma 4, p. 161; pp. 163–164)
- [Hajós’s multiplicity bound at a nonzero point](../sparse-rational-compositions/multiplicity-at-a-nonzero-point.md), for the case that $y$ is a linear polynomial in $x$ (Lemma 1, p. 159)

## Related results

- [Schinzel's theorem on squares of sparse polynomials](../conjecture-holds.md), which controls the number of terms in a polynomial from the sparsity of its square rather than bounding the degree of a composite.

## Sources

- Umberto Zannier, [*On the number of terms of a composite polynomial*](https://doi.org/10.4064/aa127-2-5), *Acta Arithmetica* **127** (2007), no. 2, 157–167. [Journal article](https://www.impan.pl/shop/publication/transaction/download/product/83902?download.pdf): Theorem 1, p. 157; field convention and auxiliary lemmas, pp. 159–161; proof of Theorem 1, §3, pp. 161–164.
