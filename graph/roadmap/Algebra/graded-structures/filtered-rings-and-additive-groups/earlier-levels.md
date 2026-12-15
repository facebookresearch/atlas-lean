# A filtration and the least upper bound of earlier levels

Let $I$ and $S$ be preordered sets. A pair of families $F,L:I\to S$ is a filtration with specified earlier levels if $F$ is monotone and the following hold for each $j\in I$:

- $F(i)\le L(j)$ whenever $i<j$;
- for every $B\in S$, if $F(i)\le B$ for every $i<j$, then $L(j)\le B$.

The formalization includes a faithful representation of $S$ by subsets. The two order conditions above do not refer to that representation. If no $i<j$ exists, the second bound makes $L(j)$ a least element of $S$. Thus $L(j)$ represents a least upper bound of the earlier levels. The definition does not require all suprema to exist in $S$, nor a greatest index strictly below $j$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsFiltration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FilteredAlgebra/Basic.lean#L48 "IsFiltration").
