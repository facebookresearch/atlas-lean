# Structured arrows from a fixed object

Fix an object $S$ of $D$ and a functor $T:C\to D$. A structured arrow from $S$ to $T$ is an object $c$ of $C$ together with $h:S\to T(c)$. A map to $(c',h')$ is an arrow $u:c\to c'$ with $T(u)\circ h=h'$. Identities and composites are those of $C$.

## Idea

For the identity functor this is the category of objects under the fixed source; choosing a singleton in sets gives pointed sets.

## Statements

- [Structured arrows from a fixed object: definition](statement.md) (`CategoryTheory.StructuredArrow`)
- [Universal structured arrows](universal-structured-arrow.md) (`CategoryTheory.StructuredArrow.IsUniversal`)

## In Mathlib

- [For a functor to a discrete subsingleton type with chosen element, structured arrows from that element form a category equivalent to the source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Discrete/StructuredArrow.lean#L32 "CategoryTheory.Discrete.structuredArrowEquivalenceOfUnique")
