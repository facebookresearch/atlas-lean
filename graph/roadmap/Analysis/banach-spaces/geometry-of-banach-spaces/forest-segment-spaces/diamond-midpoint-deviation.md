# Normalized deviation at a new diamond midpoint

Let $X$ be a real normed vector space, $n\ge0$ an integer and $f:V_{n+1}\to X$ a map on the [normalized diamond](normalized-countably-branching-diamond.md). For $e=(a,b)\in E_n$ and $i\in\mathbb N$, regard $a,b$ as old vertices of $V_{n+1}$. Define the deviation vector by

$$Z_{e,i}(f)=2^n\bigl(2f(m_{e,i})-f(a)-f(b)\bigr).$$

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normed vector space](../../normed-spaces/normed-space.md) over the real numbers.

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`deviation`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L235-L238).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
