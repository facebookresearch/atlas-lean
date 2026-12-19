# Normalized slope of a diamond edge

Let $X$ be a real normed vector space. For an integer $n\ge0$, a map $f:V_n\to X$ on the [normalized diamond](normalized-countably-branching-diamond.md) and an edge $e=(a,b)\in E_n$ in its subdivision order, define the slope vector by

$$S_n(f,e)=2^n(f(b)-f(a)).$$

## Depends on

- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normed vector space](../../normed-spaces/normed-space.md) over the real numbers.

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`slope`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L231-L233).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
