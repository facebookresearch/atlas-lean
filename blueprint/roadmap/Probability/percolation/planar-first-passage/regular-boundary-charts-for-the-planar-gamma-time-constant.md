# Regular boundary charts for the planar Gamma time constant

With independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ with the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md) and [Fréchet differentiability away from the origin](frechet-differentiability-of-the-planar-gamma-time-constant.md) for which the following chart property also holds.

Put $S=\partial\{z\in\mathbb R^2:\mu(z)\le1\}$. For each $v\in S$ there are an open set $U\subseteq\mathbb R^2$ containing $v$, a $C^1$ map $\gamma:\mathbb R\to\mathbb R^2$ with $\gamma'(t)\ne0$ for every $t\in\mathbb R$, and a function $\theta:\mathbb R^2\to\mathbb R$ continuous on $U$, such that

$$\gamma(\mathbb R)\subseteq S\cap U,\qquad \theta(\gamma(t))=t\ (t\in\mathbb R),\qquad \gamma(\theta(z))=z\ (z\in S\cap U).$$

The inverse condition makes the image exactly $S\cap U$. The norm witnessing the directional limit, differentiability, and charts is a single witness, and no strict convexity conclusion is asserted.

## Depends on

- [A directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)

## Proof depends on

- [Fréchet differentiability of the planar Gamma time constant](frechet-differentiability-of-the-planar-gamma-time-constant.md)

The regular-level-set and local parametrization argument for the differentiable norm in the cited proof. The analytic step uses differentiability of that very norm and supplies the inverse on the full chart neighborhood.

## Expansion

Separate the regularity and nonvanishing derivative on the unit level from construction of the local parametrization, its domain $\mathbb R$, and the extension of its inverse to a function continuous on $U$. Use the same deterministic Gamma mean norm as for the first two conclusions.

## Sources

- [Named Lean theorem `OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L19-L27), [chart and combined target definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Target.lean#L11-L33), and [use of one norm through the proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/AnalyticSpecialization.lean#L52-L75).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GammaPassage.json) and [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), `GammaPassage` entry.
- [Earlier pinned source statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.lean#L107-L109).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/212.md).
- [Accompanying manuscript: Strict convexity and differentiability of the planar exponential first-passage limit shape](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf).
