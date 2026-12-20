# The free groupoid of a category

For a category $C$, start with the free groupoid on its underlying quiver. Quotient its arrows so that an identity arrow of $C$ represents the empty path and each composite in $C$ represents the concatenation of its factors. This gives the free groupoid of $C$.

## Idea

Adding formal inverses to edges is not quite enough: the construction must also remember the identities and composites that already held in the category.

## Statements

- [The free groupoid of a category: definition](statement.md) (`CategoryTheory.FreeGroupoid`)

## In Mathlib

- [Free groupoids (`FreeGroupoid`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid/FreeGroupoid.lean#L61 "Quiver.FreeGroupoid")
