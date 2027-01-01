# Gauss's lemma over a GCD domain

Let $R$ be an integral domain in which any two elements have a greatest common divisor, let $K$ be a field of fractions of $R$, and let $p\in R[X]$ be primitive: every $r\in R$ such that the constant polynomial $r$ divides $p$ is a unit. Then $p$ is [irreducible](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) in $R[X]$ if and only if its image in $K[X]$ is irreducible in $K[X]$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L257 "Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map").
