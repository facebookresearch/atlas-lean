# Separation of diamond midpoint deviations

Let $n\ge0$ be an integer, $X$ a real normed vector space, $s\in\mathbb R$ and $f:V_{n+1}\to X$ a map on the [normalized diamond](normalized-countably-branching-diamond.md). Suppose that

$$s\,d_{n+1}(u,v)\le\|f(u)-f(v)\|\qquad(u,v\in V_{n+1}).$$

For every $e\in E_n$ and all distinct $i,j\in\mathbb N$, the [midpoint deviations](diamond-midpoint-deviation.md) satisfy

$$2s\le\|Z_{e,i}(f)-Z_{e,j}(f)\|.$$

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normalized deviation at a new diamond midpoint](diamond-midpoint-deviation.md)

## Proof depends on

- [Distance between distinct midpoints of one diamond edge](diamond-sibling-distance.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`deviation_sub`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L252-L257), [`deviation_separated`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L259-L267).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
