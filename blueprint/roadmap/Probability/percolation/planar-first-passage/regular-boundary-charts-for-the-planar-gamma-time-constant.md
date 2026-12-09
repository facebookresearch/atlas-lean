# Regular boundary charts for the planar Gamma time constant

The statement that, with independent measurable Gamma weights of shape $a>0$ and rate $b>0$ on unoriented nearest-neighbor edges of $\mathbb Z^2$, there exists a deterministic norm $\mu$ with the [directional passage-time limit](directional-time-constant-for-planar-gamma-weights.md) and [Fréchet differentiability away from the origin](frechet-differentiability-of-the-planar-gamma-time-constant.md) for which the following chart property also holds.

Put $S=\partial\{z\in\mathbb R^2:\mu(z)\le1\}$. The chart property is that for each $v\in S$ there are an open set $U\subseteq\mathbb R^2$ containing $v$, a $C^1$ map $\gamma:\mathbb R\to\mathbb R^2$ with $\gamma'(t)\ne0$ for every $t\in\mathbb R$, and a function $\theta:\mathbb R^2\to\mathbb R$ continuous on $U$, such that

$$\gamma(\mathbb R)\subseteq S\cap U,\qquad \theta(\gamma(t))=t\ (t\in\mathbb R),\qquad \gamma(\theta(z))=z\ (z\in S\cap U).$$

The inverse condition makes the image exactly $S\cap U$. The statement asks for one norm witnessing the directional limit, differentiability, and charts; it makes no strict convexity claim.

## Depends on

- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)

## Proof depends on

- [Fréchet differentiability of the planar Gamma time constant](frechet-differentiability-of-the-planar-gamma-time-constant.md)

A regular-level-set and local parametrization argument for the differentiable norm. The analytic step would have to use differentiability of that very norm and supply the inverse on the full chart neighborhood.

## Expansion

Separate the regularity and nonvanishing derivative on the unit level from construction of the local parametrization, its domain $\mathbb R$, and the extension of its inverse to a function continuous on $U$. Use the same deterministic Gamma mean norm as for the first two conclusions.

## Remarks

**The source's version.**

> For independent Gamma edge weights with any fixed shape $\kappa > 0$ and rate $\lambda > 0$, the norm $\mu$ is Fréchet differentiable at every nonzero vector, and $\partial\mathcal B$ is a $C^1$ curve.

— OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape* (September 24, 2026), Theorem 1.2 (Differentiability for Gamma weights), Section 1, where "Its unit ball $\mathcal B=\{v:\mu(v)\le1\}$ is the limit shape." Lemma 7.1 (Convex boundary regularity), Section 7: "For a norm on $\mathbb R^2$, Fréchet differentiability at every nonzero vector is equivalent to uniqueness of the supporting line at every point of its unit sphere. These conditions are also equivalent to the unit sphere being a regular $C^1$ curve."

## Sources

- [Accompanying manuscript: Strict convexity and differentiability of the planar exponential first-passage limit shape](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf). The source is a preprint; no published version is listed.
