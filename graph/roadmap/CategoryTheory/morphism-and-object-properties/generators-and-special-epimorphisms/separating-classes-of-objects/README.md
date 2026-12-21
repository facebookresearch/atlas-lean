# Separating classes of objects

A class $P$ of objects of a category separates arrows if, given parallel arrows $f,g:X\to Y$, equality of $f\circ h$ and $g\circ h$ for every $h:G\to X$ with $G$ in $P$ implies $f=g$.

## Idea

A difference between two arrows must be visible to at least one probe from the class. In sets, a map from a singleton probes one element.

## Statements

- [Separating classes of objects: definition](statement.md) (`CategoryTheory.ObjectProperty.IsSeparating`)

## In Mathlib

- [The singleton is a separator in the category of types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Type.lean#L22 "CategoryTheory.Types.isSeparator_punit")
