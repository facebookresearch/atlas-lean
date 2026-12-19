# All-pairs diamond bound in the two segment spaces

Use the real [segment-norm completions](segment-coordinate-space.md) $J(V)$ and their closed coordinate spans $X(V)\subseteq J(V)^*$. Let $F$ be the disjoint union, over integers $h\ge1$, of the trees of words in $\mathbb N$ of length at most $h$. Let $T$ consist of all finite words in $\mathbb N$. Each tree includes the empty word, and the order is by prefix within each tree, with different components incomparable.

Take $Y$ to be either the full continuous dual $J(F)^*$ or the closed coordinate span $X(T)$, both with the dual norm. Let $k\ge0$ be an integer and let $V_k,d_k$ be the vertices and distance of the [normalized diamond](normalized-countably-branching-diamond.md) of depth $k$. For any map $f:V_k\to Y$ and reals $D,s$ with $s>0$, suppose

$$s\,d_k(u,v)\le\|f(u)-f(v)\|\le Ds\,d_k(u,v)\qquad(u,v\in V_k).$$

Then

$$1+\frac{k}{4}\le D^2.$$

## Depends on

- [Coordinate space of a segment-norm completion](segment-coordinate-space.md)
- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)

## Proof depends on

- [Quadratic lenses in the forest dual and the tree coordinate span](quadratic-lenses-in-segment-spaces.md)
- [Depth bound for squared slopes in a quadratic lens space](diamond-squared-slope-bound.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`Family.test, primalSeminorm`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L23-L53), [`JamesSpace, Dual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L129-L133), [`CoordinatePredual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L189-L202), [`ForestDual, InfinitePredual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L236-L271), [`distortion_bound`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L313-L329), [`headline`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L355-L358), [`hasDistortion_iff_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/Descent.lean#L87-L102), [`headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/Descent.lean#L104-L115).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
- OpenAI, [all-pairs statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DiamondDistortion.lean#L302-L311) and [scope, family 331](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/331.md#L23-L25).
