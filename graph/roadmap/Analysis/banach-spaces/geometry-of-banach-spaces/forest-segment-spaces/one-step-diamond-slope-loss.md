# One step of squared slope loss

Let $X$ be a real normed vector space with the [quadratic lens property](quadratic-lens-property.md). Fix an integer $n\ge0$, reals $s>0$ and $B$, and a map $f:V_{n+1}\to X$ on the [normalized diamond](normalized-countably-branching-diamond.md). Suppose that

$$\begin{aligned}
s\,d_{n+1}(u,v)&\le\|f(u)-f(v)\| &&(u,v\in V_{n+1}),\\
\|S_{n+1}(f,e')\|^2&\le B &&(e'\in E_{n+1}).
\end{aligned}$$

For the restriction $g$ of $f$ to the old vertices $V_n$, every [normalized slope](diamond-edge-slope.md) at level $n$ satisfies

$$\|S_n(g,e)\|^2\le B-\frac{s^2}{4}\qquad(e\in E_n).$$

## Depends on

- [Normed vector space](../../normed-spaces/normed-space.md) over the real numbers.
- [Quadratic lens property for separated sequences](quadratic-lens-property.md)
- [Normalized countably branching diamond](normalized-countably-branching-diamond.md)
- [Normalized slope of a diamond edge](diamond-edge-slope.md)

## Proof depends on

- [Slopes on the two halves of a diamond path](diamond-child-slopes.md)
- [Separation of diamond midpoint deviations](diamond-midpoint-separation.md)

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`squared_stretch_loss`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L277-L305) (successor case, local assertion `hold`).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
