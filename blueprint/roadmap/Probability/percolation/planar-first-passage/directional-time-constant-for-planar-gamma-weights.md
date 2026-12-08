# A directional time-constant norm for planar Gamma weights

On a probability space, give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable passage time with Gamma law of shape $a>0$ and rate $b>0$. Index an edge by its lower endpoint and the positive coordinate direction along that edge. Let $T(x,y)$ be the infimum of the sums of the weights along all finite nearest-neighbor walks from $x$ to $y$, counting repeated traversals and allowing a walk of length zero.

There exists a deterministic norm $\mu$ on $\mathbb R^2$ such that, for each fixed $v\in\mathbb R^2$, almost surely

$$\lim_{t\to +\infty}\frac{T(0,\lfloor tv\rfloor)}{t}=\mu(v).$$

Here $t$ tends to infinity through real values and the floor is coordinatewise. The exceptional null set may depend on the direction.

## Depends on

- [Planar first-passage metric and time constant](planar-passage-time-and-time-constant.md)

## Proof depends on

Norm laws and nondegeneracy for the deterministic Gamma mean norm, almost-sure limits along lattice directions, and the extension from those limits to the real-time directional limit in the stated rounding convention.

## Expansion

Separate the summability of normalized deviations for each lattice direction from the approximation of a fixed real direction and the passage-time comparison at the rounded endpoints. Do not assume a shape theorem or a candidate norm as an input to the claimed existence result.

## Sources

- [Named Lean theorem `OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L19-L27), [time-constant conjunct of its target](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Target.lean#L23-L33), and [directional-limit step in the proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/ActualTimeConstant.lean#L13-L19).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GammaPassage.json) and [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), `GammaPassage` entry.
