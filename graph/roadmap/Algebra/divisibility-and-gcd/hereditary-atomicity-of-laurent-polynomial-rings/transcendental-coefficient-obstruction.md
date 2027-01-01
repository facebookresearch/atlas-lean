# A non-atomic Laurent subring from a transcendental coefficient

Let $R$ be a commutative integral domain of prime characteristic $p$ and $x$ an
indeterminate. Suppose $w\in R$ is transcendental over the prime field $\mathbb F_p$.
In $R[x,x^{-1}]$ take the unital subring

$$
S=\mathbb F_p[x,wx^{-n}:n\ge 0].
$$

The generator with $n=0$ is $w$. The elements of $S$ are exactly the Laurent polynomials
with coefficients in $\mathbb F_p[w]$ whose coefficients at negative exponents are divisible
by $w$ in $\mathbb F_p[w]$.

The units of $S$ are the nonzero elements of $\mathbb F_p$. The irreducible divisors of
$w$ in $S$ are precisely $ux$ with $u\in\mathbb F_p^\times$. In $S$ the element $w$ is a
nonzero nonunit that is not a finite product of irreducibles, even if $w$ is a unit of $R$.

## Depends on

- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md), with the same identity as the Laurent ring.
- [Algebraic element](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md), for transcendence as the absence of a nonzero polynomial relation.
- [Irreducible elements in a monoid](../irreducible-elements.md), with both factors and their possible inverses tested in $S$.

## Proof depends on

- [Polynomials in one variable](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the coefficient ring $\mathbb F_p[w]$ and for multiplication after clearing negative powers of $x$.
- Degrees add for nonzero polynomials over a field. In a Laurent polynomial ring over a domain both the least and greatest exponents of nonzero terms add under multiplication.

## Expansion

Identify the coefficient ring using transcendence. Determine the possible coefficients
and exponents of divisors of $w$, distinguishing divisibility by $w$ in the coefficient
ring from divisibility in $R$.

## Sources

The unit, divisor and factorization statements are derived here for the
[positive-characteristic obstruction](laurent-polynomial-criterion.md#sources) (not read; unverified).
