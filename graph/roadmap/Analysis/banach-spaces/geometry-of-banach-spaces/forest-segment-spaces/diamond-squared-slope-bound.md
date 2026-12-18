# Depth bound for squared slopes in a quadratic lens space

Let $X$ be a real normed vector space with the [quadratic lens property](quadratic-lens-property.md). Let $k\ge0$ be an integer and $f:V_k\to X$ a map on the [normalized diamond](normalized-countably-branching-diamond.md). For real $s>0$ and $B\in\mathbb R$, suppose

$$s\,d_k(u,v)\le\|f(u)-f(v)\|\quad(u,v\in V_k),\qquad
\|S_k(f,e)\|^2\le B\quad(e\in E_k),$$

where $S_k$ is the [normalized slope](diamond-edge-slope.md). Then

$$s^2\left(1+\frac{k}{4}\right)\le B.$$

## Depends on

- [Normed vector space](../../normed-spaces/normed-space.md) over the real numbers.
- [Quadratic lens property for separated sequences](quadratic-lens-property.md)
- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normalized slope of a diamond edge](diamond-edge-slope.md)

## Proof depends on

- [Preservation of distances between old diamond vertices](diamond-old-vertex-distances.md)
- [One step of squared slope loss](one-step-diamond-slope-loss.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`distance_edge`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L221-L223), [`squared_stretch_loss`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L275-L311).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
