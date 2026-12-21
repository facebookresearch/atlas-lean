# The end as a multiequalizer

Let $J,C$ be categories and $F:J^{\mathrm{op}}\times J\to C$ a bifunctor admitting an end. Its chosen end is the multiequalizer of the diagonal objects $F(j,j)$: a map into it specifies components to the $F(j,j)$ such that for each $a:i\to j$, applying $F(i,a)$ to the $i$-component agrees with applying $F(a,j)$ to the $j$-component, both landing in $F(i,j)$.

Source: Mathlib, [`CategoryTheory.Limits.end_`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L213 "CategoryTheory.Limits.end_").
