# A preimage as a union of fibers

Let $f:A\to B$ be a function and $S\subseteq B$ any set. Then

$$
\bigcup_{y\in S}f^{-1}(\{y\})=f^{-1}(S).
$$

The union may be empty, and $S$ need not be contained in the image of $f$.

## Sources

- Mathlib, [`Set.biUnion_preimage_singleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Lattice/Image.lean#L417-L418 "Set.biUnion_preimage_singleton").
