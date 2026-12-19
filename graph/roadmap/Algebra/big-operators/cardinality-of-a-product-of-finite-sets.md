# Counting tuples with independent finite coordinate sets

Let $I$ be a finite index set with decidable equality. For each $i\in I$ let $T_i$ be a finite subset of a set $B_i$. The number of tuples $u$ with $u_i\in T_i$ for every $i\in I$ is $\prod_{i\in I}|T_i|$. An empty index set gives one tuple; an empty coordinate set gives none.

## Sources

- Mathlib, [`Fintype.card_piFinset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/BigOperators.lean#L126-L127), `Mathlib.Data.Fintype.BigOperators`, revision `fc4f59e577fe`.
