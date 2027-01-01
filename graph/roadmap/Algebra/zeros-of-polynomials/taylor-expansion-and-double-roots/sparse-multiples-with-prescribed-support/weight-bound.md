# Weight bound for a nonzero root of high multiplicity

Let $K$ be a field, $f\in K[X]$ a nonzero polynomial and $a\in K$ nonzero. Suppose that $K$ has characteristic zero or has prime characteristic $p$ with $\deg f<p$. The weight of $f$ is the number of exponents with nonzero coefficient.

If $a$ has multiplicity at least $k$ in $f$, meaning that $(X-a)^k$ divides $f$ for an integer $k\ge 1$, then the weight of $f$ is at least $k+1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for coefficients and multiplication in $K[X]$.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for field characteristic.

## Proof depends on

- [Removing one term of a polynomial by differentiation](removing-one-term-by-differentiation.md), for an induction on $k$ that treats characteristic zero and degree below the characteristic together
- [The factor theorem for a linear polynomial](../../../polynomials/univariate-polynomial-arithmetic/factor-theorem.md), for the first step $k=1$: if $X-a$ divides $f$, then $f(a)=0$

## Related results

- [Hajós’s multiplicity bound at a nonzero point](../../../polynomials/squares-of-sparse-polynomials/sparse-rational-compositions/multiplicity-at-a-nonzero-point.md), over an algebraically closed field of characteristic zero: it follows from the bound here for the polynomial $f-f(a)$, whose weight is at most the number of nonconstant terms of $f$ plus one

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475. Read as [arXiv:math/0512239v2](https://arxiv.org/abs/math/0512239v2); locators are for that version: Theorem 3 and the following paragraph, p. 2; proof and characteristic restriction, pp. 4–5; Lemma 1, p. 1, as recalled from Brindza.
