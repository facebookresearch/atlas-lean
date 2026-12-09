# Fréchet differentiability of the planar Gamma time constant

On a probability space, with independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ on $\mathbb R^2$ satisfying the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md) and Fréchet differentiable at every nonzero vector of $\mathbb R^2$. The norm that is differentiable is the same norm that gives the limit.

## Depends on

- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)

## Expansion

Separate the probabilistic no-corner estimate from the analytic extension off the slope wedge. The former must cover $0<a<1$ as well as $a\ge1$; do not assume a Gamma density bounded near zero. No strict convexity claim is made here.

## Remarks

**The source's version.**

> For independent Gamma edge weights with any fixed shape $\kappa > 0$ and rate $\lambda > 0$, the norm $\mu$ is Fréchet differentiable at every nonzero vector, …

— OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape* (September 24, 2026), Theorem 1.2 (Differentiability for Gamma weights), Section 1.

## Sources

- [Accompanying manuscript: Strict convexity and differentiability of the planar exponential first-passage limit shape](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
- Proved in the openai/math formal development ([OAI.GammaFPP.gamma_differentiability](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean), commit fd4aeeb2), checked with Comparator v4.34.0 against the challenge statement lean/ComparatorChallenges/GammaPassage.lean, permitting only the axioms propext, Quot.sound and Classical.choice; certificate record (run of 2026-10-10): [cert-machine, openai-math-kernel.json, GammaPassage row](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json).
