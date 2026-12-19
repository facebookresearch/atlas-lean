# Distance between distinct midpoints of one diamond edge

In the [normalized diamonds](normalized-countably-branching-diamond.md), fix an integer $n\ge0$ and an edge $e\in E_n$. For distinct indices $i,j\in\mathbb N$, the new midpoints on the two paths replacing $e$ satisfy

$$d_{n+1}(m_{e,i},m_{e,j})=\frac{2}{2^{n+1}}.$$

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)

## Proof depends on

- [Connectivity of the diamond graphs](connected-countably-branching-diamonds.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`dist_siblings`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L192-L201), [`distance_siblings`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L225-L227).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
