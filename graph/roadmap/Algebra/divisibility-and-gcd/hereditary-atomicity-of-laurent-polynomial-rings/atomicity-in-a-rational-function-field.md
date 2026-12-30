# Atomicity of subrings of a rational function field over an algebraic extension of a finite field

Let $p$ be prime and let $K$ be a field algebraic over $\mathbb F_p$, possibly of infinite
degree. Let $x$ be an indeterminate. For every unital subring $S$ of $K(x)$, each nonzero
nonunit of $S$ is a finite product of irreducibles of $S$.

The subring need not contain $K$. Units and irreducibles are taken in $S$, not in the
field $K(x)$. No uniqueness of the factorization is asserted.

## Depends on

- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)
- [Polynomial fractions with regular denominators](../../../FieldTheory/transcendental-extensions/rational-functions-over-a-commutative-ring/total-fractions.md), here over a field.
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)
- [Irreducible elements in a monoid](../irreducible-elements.md)

## Proof depends on

- [Units and poles in a rational function subring](units-and-poles.md), for detecting nonunits by zeros at points where the whole subring has no poles.
- [The multiset of polynomial roots](../../zeros-of-polynomials/polynomial-root-multiset.md), for finiteness of the set of finite zeros.
- [Root multiplicity in a product](../../zeros-of-polynomials/taylor-expansion-and-double-roots/repeated-roots-of-new-polynomial-pell-factors/multiplicities-and-distinct-roots/product-multiplicity.md), for additivity at finite points. At infinity use additivity of degree for products of nonzero polynomials.

## Expansion

Count the zeros with multiplicity at points where the entire subring is free of poles,
including infinity when applicable. Separate additivity of this count from the induction
that produces a factorization.

## Sources

The statement is derived here for the rational function field in the
[Laurent polynomial criterion](laurent-polynomial-criterion.md#sources) (not read; unverified).
