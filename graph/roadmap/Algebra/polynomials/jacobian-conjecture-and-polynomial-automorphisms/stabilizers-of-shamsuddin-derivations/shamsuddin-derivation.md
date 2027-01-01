# Shamsuddin derivations and simplicity

Let $K$ be a field of characteristic zero, let $n\ge 1$ be an integer and put
$R=K[X,Y_1,\ldots,Y_n]$. For each $1\le i\le n$ choose $a_i,b_i\in K[X]$.
The $a_i$ need not be pairwise distinct.

The **Shamsuddin derivation** with these coefficients is the $K$-linear derivation
$d:R\to R$ determined by

$$
d(X)=1,\qquad d(Y_i)=a_i(X)Y_i+b_i(X)\quad(1\le i\le n).
$$

Here a derivation satisfies $d(fg)=d(f)g+f d(g)$ for all $f,g\in R$. An ideal $I$ of
$R$ is *stable under $d$* if $d(f)\in I$ for every $f\in I$. The derivation is *simple*
if its only stable ideals are $(0)$ and $R$. This condition concerns all ideals, not just
principal ideals.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Linear map](../../../modules/linear-map.md)
- [Relative derivation](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), with values in the algebra itself.
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)

## Proof depends on

- [A polynomial derivation as a sum of partial derivatives](../../../../Analysis/approximation-theory/polynomial-approximation-with-derivatives-in-sev/mk-derivation-eq-sum-pderiv.md), with the displayed coordinate values.

## Sources

- [Bertoncello and Levcovitz](README.md#sources), for the derivation and simplicity conventions (not read; unverified).
