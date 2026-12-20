# Finite strings of composable arrows: definition

Fix a category $C$ and a natural number $n$. A string of $n$ composable arrows in $C$ is a functor from the ordered set $\{0,\ldots,n\}$ to $C$, with one indexing arrow $i\to j$ whenever $i\le j$. There are $n+1$ positions; the map on a longer interval is the composite of the successive arrows.

Source: Mathlib, [`CategoryTheory.ComposableArrows`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ComposableArrows/Basic.lean#L65 "CategoryTheory.ComposableArrows").
