# Quadratic lenses in the forest dual and the tree coordinate span

Use the real [segment-norm completions](segment-coordinate-space.md) $J(V)$ and their closed coordinate spans $X(V)\subseteq J(V)^*$. Let $F$ be the disjoint union, over integers $h\ge1$, of the trees of words in $\mathbb N$ of length at most $h$. Let $T$ consist of all finite words in $\mathbb N$. Each tree includes the empty word, and the order is by prefix within each tree, with different components incomparable.

The full continuous dual $J(F)^*$ and the closed coordinate span $X(T)$ both have the [quadratic lens property](quadratic-lens-property.md), with coefficient $1/16$ for the squared separation.

## Depends on

- [Coordinate space of a segment-norm completion](segment-coordinate-space.md)
- [Quadratic lens property for separated sequences](quadratic-lens-property.md)

## Proof depends on

- [Midpoint-lens tail estimate in the two segment spaces](midpoint-lens-tail-estimates-for-segment-norms.md)

## Expansion

Separate finite ancestral approximation in the full forest dual from approximation in the closed tree coordinate span. Isolate the finite-head estimate for a pair from a bounded sequence and the passage from tail control to the separated-sequence inequality.

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`Family.test, primalSeminorm`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L23-L53), [`JamesSpace, Dual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L129-L133), [`CoordinatePredual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L189-L202), [`ForestDual, InfinitePredual`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.lean#L236-L271), [`separated_lens`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/Ancestry.lean#L1266-L1274), [`full_dual_approximation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/ForestModels.lean#L195-L197), [`coordinate_predual_approximation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/Ancestry.lean#L1201-L1205), [`forest_quadratic_lens, infinite_quadratic_lens`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L342-L353).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
