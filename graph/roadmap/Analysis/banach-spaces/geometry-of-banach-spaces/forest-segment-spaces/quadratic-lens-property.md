# Quadratic lens property for separated sequences

A normed abelian group $X$, written additively, has the *quadratic lens property* if the following holds for every $x\in X$, sequence $(z_i)_{i\in\mathbb N}$ in $X$, and real numbers $R\ge0$ and $\varepsilon>0$. If

$$\|x+z_i\|\le R,\quad \|x-z_i\|\le R\quad(i\in\mathbb N),\qquad
\|z_i-z_j\|\ge\varepsilon\quad(i\ne j),$$

then

$$\|x\|^2+\frac{\varepsilon^2}{16}\le R^2.$$

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`QuadraticLens`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L269-L273).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
