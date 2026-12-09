# Regular boundary charts for the planar Gamma time constant

On a probability space, with independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ with the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md) and [Fréchet differentiability away from the origin](frechet-differentiability-of-the-planar-gamma-time-constant.md) for which the following chart property also holds.

Put $S=\partial\{z\in\mathbb R^2:\mu(z)\le1\}$. For each $v\in S$ there are an open set $U\subseteq\mathbb R^2$ containing $v$, a $C^1$ map $\gamma:\mathbb R\to\mathbb R^2$ with $\gamma'(t)\ne0$ for every $t\in\mathbb R$, and a function $\theta:\mathbb R^2\to\mathbb R$ continuous on $U$, such that

$$\gamma(\mathbb R)\subseteq S\cap U,\qquad \theta(\gamma(t))=t\ (t\in\mathbb R),\qquad \gamma(\theta(z))=z\ (z\in S\cap U).$$

One norm witnesses the directional limit, differentiability, and charts; no strict convexity claim is made.

## Depends on

- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)

## Proof depends on

- [Fréchet differentiability of the planar Gamma time constant](frechet-differentiability-of-the-planar-gamma-time-constant.md)

## Expansion

Separate the regularity and nonvanishing derivative on the unit level from construction of the local parametrization, its domain $\mathbb R$, and the extension of its inverse to a function continuous on $U$. Use the same deterministic Gamma mean norm as for the first two conclusions.

## Remarks

**The source's version.**

> For independent Gamma edge weights with any fixed shape $\kappa > 0$ and rate $\lambda > 0$, the norm $\mu$ is Fréchet differentiable at every nonzero vector, and $\partial\mathcal B$ is a $C^1$ curve.

— OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape* (September 24, 2026), Theorem 1.2 (Differentiability for Gamma weights), Section 1, where "Its unit ball $\mathcal B=\{v:\mu(v)\le1\}$ is the limit shape." Lemma 7.1 (Convex boundary regularity), Section 7: "For a norm on $\mathbb R^2$, Fréchet differentiability at every nonzero vector is equivalent to uniqueness of the supporting line at every point of its unit sphere. These conditions are also equivalent to the unit sphere being a regular $C^1$ curve."

## Sources

- [Accompanying manuscript: Strict convexity and differentiability of the planar exponential first-passage limit shape](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
- Proved in the openai/math formal development ([OAI.GammaFPP.gamma_differentiability](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean), commit fd4aeeb2), checked with Comparator v4.34.0 against the challenge statement lean/ComparatorChallenges/GammaPassage.lean, permitting only the axioms propext, Quot.sound and Classical.choice; certificate record (run of 2026-10-10): [cert-machine, openai-math-kernel.json, GammaPassage row](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json).
