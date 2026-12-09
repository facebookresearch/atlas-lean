# Fréchet differentiability of the planar Gamma time constant

With independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ satisfying the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md) and Fréchet differentiable at every nonzero vector of $\mathbb R^2$. The differentiability is for the same norm that gives the limit; it is not an additional hypothesis on a candidate norm.

## Depends on

- [A directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)

## Proof depends on

The Gamma no-corner estimate for the deterministic mean norm on the slope wedge, then coordinate-swap symmetry and norm homogeneity to obtain Fréchet differentiability at every nonzero vector. The directional-limit result identifies this same mean norm as a time constant.

## Expansion

Separate the probabilistic no-corner estimate from the analytic extension off the slope wedge. The former must cover $0<a<1$ as well as $a\ge1$; do not assume a Gamma density bounded near zero. No strict convexity claim is made here.

## Sources

- [Named Lean theorem `OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L19-L27), [its differentiability conjunct](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Target.lean#L23-L33), and [analytic extension in the proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/AnalyticSpecialization.lean#L15-L47).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GammaPassage.json) and [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), `GammaPassage` entry.
