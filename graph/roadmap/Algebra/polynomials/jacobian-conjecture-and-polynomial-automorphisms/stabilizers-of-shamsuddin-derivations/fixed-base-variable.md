# A symmetry fixes the base variable and preserves the coefficient blocks

Let $K$ be a field of characteristic zero, $n\ge 1$ an integer and $R=K[X,Y_1,\ldots,Y_n]$.
Let $d$ be the $K$-linear derivation given by $d(X)=1$ and $d(Y_i)=a_i(X)Y_i+b_i(X)$
with $a_i,b_i\in K[X]$. Suppose the only ideals stable under $d$ are $(0)$ and $R$.
Let $\rho$ be a $K$-algebra automorphism of $R$ commuting with $d$.

Then $\rho(X)=X$. For each $1\le i\le n$, write $B_i=\{j:1\le j\le n,\ a_j=a_i\}$.
There are $u_i\in K[X]$ and constants $c_{ij}\in K$ for $j\in B_i$, not all zero, with

$$
\rho(Y_i)=u_i(X)+\sum_{j\in B_i}c_{ij}Y_j.
$$

In particular, this form does not require distinct $a_i$.

## Depends on

- [Shamsuddin derivations and simplicity](shamsuddin-derivation.md)
- [Isotropy group and coordinate images](isotropy-equations.md)

## Proof depends on

- [The obstruction for equal coefficients](equal-coefficient-obstruction.md), for nonconstancy of each $a_i$.
- [Principal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Constant units over a reduced ring](../../multivariate-polynomials-and-their-coefficients/units-and-nilpotents-in-multivariate-polynomials/constant-units.md)
- [Vanishing of all partial derivatives](../../../not-yet-classified/pderiv-aeval/pderiv-all-eq-zero-iff.md), applied in the $Y$ variables over the characteristic-zero domain $K[X]$.
- [Polynomials in one variable](../../univariate-polynomial-arithmetic/polynomial-ring.md), for coefficient comparison under translation.

## Expansion

Separate the possible translation of $X$, the restrictions on the partial derivatives of
$\rho(Y_i)$, and the exclusion of nonzero translations permuting the distinct $a_i$.

## Sources

The assertion is derived here using the [Shamsuddin derivation](shamsuddin-derivation.md)
and [isotropy](isotropy-equations.md) conventions.
