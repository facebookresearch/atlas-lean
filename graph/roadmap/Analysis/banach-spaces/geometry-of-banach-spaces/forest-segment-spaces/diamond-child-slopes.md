# Slopes on the two halves of a diamond path

Let $X$ be a real normed vector space, $n\ge0$ an integer, $e=(a,b)\in E_n$ a diamond edge, and $i\in\mathbb N$. For $f:V_{n+1}\to X$, write $g$ for its restriction to the old vertices $V_n$ and $m=m_{e,i}$ for the new midpoint. The [slopes](diamond-edge-slope.md) of the two new edges satisfy

$$\begin{aligned}
S_{n+1}(f,(a,m))&=S_n(g,e)+Z_{e,i}(f),\\
S_{n+1}(f,(m,b))&=S_n(g,e)-Z_{e,i}(f),
\end{aligned}$$

where $Z_{e,i}(f)$ is the [midpoint deviation](diamond-midpoint-deviation.md).

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normalized slope of a diamond edge](diamond-edge-slope.md)
- [Normalized deviation at a new diamond midpoint](diamond-midpoint-deviation.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`slope_plus_deviation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L240-L244), [`slope_minus_deviation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L246-L250).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
