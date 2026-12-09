# Regularity and unique supports in planar exponential first passage, as a statement

Give the unoriented nearest-neighbor edges of $\mathbb Z^2$ independent measurable exponential passage times of rate $1$ on a probability space. Let $T$ be the path-sum infimum over finite nearest-neighbor walks. This is the statement that there is a deterministic norm $\mu$ such that for each fixed $v\in\mathbb R^2$, almost surely $T(0,\lfloor tv\rfloor)/t\to\mu(v)$ as real $t\to\infty$, with coordinatewise floor. The norm is Fréchet differentiable off zero.

For every $v$ with $\mu(v)=1$, there is a unique continuous linear $\ell$ satisfying $\ell(v)=1$ and $\ell(w)\le\mu(w)$ for all $w$. Locally the unit sphere is the zero set of a $C^1$ real function with nonzero derivative on its zero set. At each point $v$ of the boundary of $B=\{\mu\le1\}$, there is a unique set $L$ of the form $\{z:g(z)=g(v)\}$ for a nonzero continuous linear $g$ with $g(z)\le g(v)$ throughout $B$. At every such point there is also a regular $C^1$ curve from all of $\mathbb R$ onto $\partial B\cap U$ for some open $U\ni v$, with nowhere-zero derivative and inverse extending to a continuous function on $U$.

Auffinger, Damron and Hanson (2017) record a differentiability result for the limit shape at the edge of the percolation cone, for passage-time laws with an atom at their minimum (their Theorem 2.25, due to Auffinger and Damron), and list as their Question 4: "Show that if $F$ is a continuous distribution then the limit shape is strictly convex." As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Strict convexity and differentiability of the planar exponential first-passage limit shape" (OpenAI Math Release preprint OAI:Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026, September 24, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** Use the [planar passage-time construction](planar-passage-time-and-time-constant.md) with the exponential law. Normalized supports and supporting lines are different objects.

## Depends on

- [Planar first-passage metric and time constant](planar-passage-time-and-time-constant.md)

## Proof depends on

- [Regular boundary charts for the planar Gamma time constant, as a statement](regular-boundary-charts-for-the-planar-gamma-time-constant.md)

## Sources

- [Comparator statement: `OAI.PlanarFPP.manuscriptMain`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.lean#L91-L98), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.json). An external certificate record reports a Comparator v4.34.0 check of the development at commit fd4aeeb2: <https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L12273-L12309>.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/212.md)
- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, University Lecture Series 68, American Mathematical Society (2017), <https://doi.org/10.1090/ulect/068>: Section 2, Theorem 2.25 and Question 4; read in [arXiv:1511.03262](https://arxiv.org/abs/1511.03262).
- OpenAI, "Strict convexity and differentiability of the planar exponential first-passage limit shape", OpenAI Math Release preprint OAI:Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026, September 24, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf>. The source is a preprint; no published version is listed.
