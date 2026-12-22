# Classes closed under extensions

In a category with zero morphisms, an object property $P$ is closed under extensions if in every short exact complex $A\to B\to D$ the conditions $P(A)$ and $P(D)$ imply $P(B)$. Short exactness requires an exact complex with monic first arrow and epic second arrow.

## Idea

For an abelian group and a subgroup, the two ends are the subgroup and its quotient. Extension closure recovers membership for the original group without requiring the sequence to split.

## Statements

- [Classes closed under extensions: definition](statement.md) — `CategoryTheory.ObjectProperty.IsClosedUnderExtensions`.

## In Mathlib

- [Extension closure of a right orthogonal class](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/OrthogonalClosed.lean#L59 "CategoryTheory.ObjectProperty.instIsClosedUnderExtensionsRightOrthogonal")
