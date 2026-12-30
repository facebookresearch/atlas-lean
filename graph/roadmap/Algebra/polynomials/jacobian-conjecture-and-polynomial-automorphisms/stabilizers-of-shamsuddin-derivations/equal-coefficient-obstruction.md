# A polynomial obstruction in each block of equal coefficients

Let $K$ be a field of characteristic zero, $n\ge 1$ an integer and $R=K[X,Y_1,\ldots,Y_n]$.
Suppose the $K$-linear derivation $d$ given by $d(X)=1$ and
$d(Y_i)=a_i(X)Y_i+b_i(X)$, with $a_i,b_i\in K[X]$, is simple: the only ideals $I$ with
$d(I)\subseteq I$ are $(0)$ and $R$.

For any $a$ among the polynomials $a_i$, put $B=\{j:1\le j\le n,\ a_j=a\}$. For every
nonzero vector $(c_j)_{j\in B}\in K^B$, there is no $u\in K[X]$ satisfying

$$
u'=a u+\sum_{j\in B}c_j b_j,
$$

where $u'$ is the formal derivative with respect to $X$. It is the vector, not the
polynomial sum, that is required to be nonzero. Moreover, every $a_i$ is nonconstant.

## Depends on

- [Shamsuddin derivations and simplicity](shamsuddin-derivation.md)
- [Coefficients of the formal derivative](../../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)

## Proof depends on

- [Principal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Units of multivariate polynomial rings over reduced rings](../../multivariate-polynomials-and-their-coefficients/units-and-nilpotents-in-multivariate-polynomials/constant-units.md)

## Expansion

Separate the stable ideal associated with a polynomial solution from solvability of the
scalar equation for constant $a$, including $a=0$.

## Sources

This necessary condition is derived here. The [coefficient and simplicity conventions](shamsuddin-derivation.md)
allow several variables in a single block.
