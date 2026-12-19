# Cardinal-filtered categories

Fix a regular cardinal $\kappa$. A category $J$ is $\kappa$-filtered if every diagram in $J$ indexed by a small category having fewer than $\kappa$ arrows admits a cocone: maps from every object of the diagram to one object of $J$, compatible with all its arrows. Smallness here is relative to the universe containing the cardinal.

## Idea

A cocone does more than bound the objects of a diagram: its legs must agree on each arrow. For a poset this becomes an upper-bound condition.

## Statements

- [Cardinal-filtered categories: definition](statement.md) (`CategoryTheory.IsCardinalFiltered`)

## In Mathlib

- [The category of κ-directed posets with order embeddings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/CardinalDirectedPoset.lean#L103 "CategoryTheory.CardinalDirectedPoset")
- [Replacing a filtered index category by a directed order (`exists_cardinal_directed`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/Directed.lean#L525 "CategoryTheory.IsCardinalFiltered.exists_cardinal_directed")
