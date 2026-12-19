# Equality in a filtered colimit of sets

Let $F$ be a set-valued diagram on a filtered category. Elements $x$ at stage $i$ and $y$ at stage $j$ have equal images in the colimit type if and only if there are arrows $i\to k$ and $j\to k$ to a common stage at which the images of $x$ and $y$ agree.

## Idea

Filteredness replaces a zigzag of identifications by one comparison of the two elements at a later stage.

## Statements

- [Equality in a filtered colimit of sets: statement](statement.md) (`CategoryTheory.Functor.ιColimitType_eq_iff_of_isFiltered`)

## In Mathlib

- [Filtered colimits of sets (`Rel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Types/Filtered.lean#L42 "CategoryTheory.Limits.Types.FilteredColimit.Rel")
