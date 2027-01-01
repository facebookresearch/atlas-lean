# Two new sign changes at one exponent

For $P\in\mathbb R[X]$, $j\ge0$ an integer and $c\in\mathbb R$, let $a$ be the coefficient of $X^j$ in $P$ and set $Q=P+cX^j$. Count sign changes $V$ in ascending order of exponent after omitting zeros. Then

$$
V(Q)\le V(P)+2.
$$

Equality holds exactly when all three conditions below hold:

1. There are nonzero coefficients of $P$ both below and above $j$.
2. The nearest such coefficients on the two sides have the same sign $\sigma\in\{-1,1\}$, and $\sigma a\ge0$.
3. $\sigma(a+c)<0$.

In particular equality preserves the least and greatest exponents with nonzero coefficients. The criterion allows insertion at a gap as well as reversal of an existing sign.

## Depends on

- [Sign variations of a polynomial with zero coefficients omitted](../positive-roots-and-sign-variations/coefficient-sign-variation.md), for $V(h)$ after zero coefficients are omitted; reversing the remaining signs preserves the count of changes.
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb R$, for $P$, $Q=P+cX^j$ and their coefficients.

## Proof depends on

- [Number of sign changes of a sign pattern](../sign-changes.md)

## Expansion

Check the source for the one-term bound and its equality case. Compare the adjacent signs across the altered position before and after the change, including when a zero appears or disappears.

## Sources

- F. Bihan and B. El Hilany, *A sharp bound on the number of real intersection points of a sparse plane curve with a line*, DOI 10.1016/j.jsc.2016.12.003.
