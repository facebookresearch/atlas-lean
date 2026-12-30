# Polynomials over a real closed field factor into linear and positive quadratic factors

Let $F$ be a [real closed field](real-closed-field.md) with a total order compatible with its field operations. Every nonzero polynomial $f\in F[X]$ is a product

$$
f=c\,\prod_{j=1}^{r}(X-a_j)\,\prod_{l=1}^{s}\bigl((X-p_l)^2+q_l^2\bigr)
$$

with $r,s\ge0$, $c,a_j,p_l,q_l\in F$, $c\ne0$ and $q_l\ne0$ for all $l$. Each quadratic factor takes only positive values on $F$, so the elements $a_1,\ldots,a_r$ are the roots of $f$ in $F$.

## Depends on

- [Real closed field](real-closed-field.md)
- [An ordered field](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $F$

## Proof depends on

- [Nonnegative elements are exactly the squares](nonnegative-squares.md)
- [Quadratic formula over a field](../../../../Analysis/complex-analysis/geometric-function-theory/injective-holomorphic-maps/joukowsky-map-and-the-slit-plane/quadratic-formula-over-a-field.md), over $F(\sqrt{-1})$, where every element is a square and $2$ is invertible
- An irreducible polynomial of degree $n$ over a field $F$ has a quotient ring $F[T]/(p)$ that is a field of degree $n$ over $F$ (`AdjoinRoot` in Mathlib), for the construction of $F(\sqrt{-1})$ from $T^2+1$
- [Splitting fields exist](../../normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The fundamental theorem of symmetric polynomials](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/fundamental-theorem.md) and [Viète’s formulas for a product of linear factors](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md)
- [Degree gives Euclidean division over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)

## Expansion

A good expansion has a page for the main step: every nonconstant polynomial over $F$ has a root in $F(\sqrt{-1})$, by induction on the exponent of $2$ in the degree. It also compares the statement with one of the books cited below and gives the place.

## Sources

- J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 36, Springer, 1998, doi:[10.1007/978-3-662-03718-8](https://doi.org/10.1007/978-3-662-03718-8), Chapter 1: background, for real closed fields.
- S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd edition, Algorithms and Computation in Mathematics 10, Springer, 2006, doi:[10.1007/3-540-33099-2](https://doi.org/10.1007/3-540-33099-2), Chapter 2: background, for real closed fields.
- The proof is derived here.
