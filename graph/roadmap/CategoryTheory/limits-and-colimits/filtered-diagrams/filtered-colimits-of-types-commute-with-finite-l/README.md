# Filtered colimits of types commute with finite limits

Fix a universe $v$ and a filtered category $K$ whose type of objects is equivalent to a type in $v$. The functor from $K$-diagrams of $v$-small types to $v$-small types that takes a diagram to its colimit preserves finite limits: it sends every limiting cone of finite shape to a limiting cone.

## Idea

A finite limit imposes finitely many compatibility equations. Filteredness lets one move finitely many representatives, and the equalities among them, to a common stage.

## Statements

- [Finite limits survive filtered colimits of types](finite-limits-survive-filtered-colimits-of-types.md) — `CategoryTheory.Limits.filtered_colim_preservesFiniteLimits_of_types`.

## In Mathlib

- [The AB5 condition for types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Types.lean#L28 "CategoryTheory.Limits.instAB5Type")
- [A converse criterion for filteredness — `CategoryTheory.isFiltered_of_nonempty_limit_colimit_to_colimit_limit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/OfColimitCommutesFiniteLimit.lean#L30 "CategoryTheory.isFiltered_of_nonempty_limit_colimit_to_colimit_limit")
