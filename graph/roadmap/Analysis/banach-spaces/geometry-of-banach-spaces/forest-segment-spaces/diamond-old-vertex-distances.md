# Preservation of distances between old diamond vertices

Let $n\ge0$ be an integer. In the [normalized diamonds](normalized-countably-branching-diamond.md), identify $V_n$ with its copy among the old vertices in $V_{n+1}$. Then

$$d_{n+1}(u,v)=d_n(u,v)\qquad(u,v\in V_n).$$

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)

## Proof depends on

- [Connectivity of the diamond graphs](connected-countably-branching-diamonds.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`dist_old`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L177-L190), [`distance_old`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L216-L219).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
