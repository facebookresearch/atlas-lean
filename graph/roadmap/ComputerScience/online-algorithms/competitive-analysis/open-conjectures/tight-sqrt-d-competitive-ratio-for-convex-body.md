# Optimal competitive ratio of order square root of d for convex body chasing

Is there an online algorithm for chasing convex sets in Euclidean space $\mathbb{R}^d$ with competitive ratio $O(\sqrt{d})$, independent of the number of requests? The lower bound $\sqrt{d}$ holds for every algorithm, and the best general upper bound in the cited sources is $\min\{d, O(\sqrt{d\log T})\}$ for $T$ requests.

**Problem.** Fix $d \ge 1$ and the Euclidean norm $\|\cdot\|$ on $\mathbb{R}^d$. The player starts at $x_0 \in \mathbb{R}^d$. Requests $K_1, \dots, K_T$ are nonempty closed convex subsets of $\mathbb{R}^d$ revealed one at a time; after $K_t$ is revealed the player chooses $x_t \in K_t$, knowing only $K_1, \dots, K_t$. The cost is $\sum_{t=1}^{T}\|x_t - x_{t-1}\|$, and $\mathrm{OPT}$ is the infimum of this cost over all sequences with $y_0 = x_0$ and $y_t \in K_t$ chosen with all requests known.

**Question.** Is there a constant $C$ such that for every $d \ge 1$ there is a deterministic online algorithm whose cost is at most $C\sqrt{d}\cdot\mathrm{OPT}$ for every $x_0$, every $T \ge 1$ and every request sequence?

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: an algorithm with a proof that its cost is $O(\sqrt{d})\cdot\mathrm{OPT}$ with no dependence on $T$.
- A negative answer: request sequences in $\mathbb{R}^d$ forcing every online algorithm to ratio $\omega(\sqrt{d})$; by the $O(\sqrt{d\log T})$ upper bound such sequences need a number of requests $T$ that grows with $d$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Friedman and Linial introduced the problem, proved the lower bound $\sqrt{d}$ and conjectured that a finite competitive ratio exists in every dimension. Argue, Gupta, Guruganesh and Tang obtain ratio $O(d)$, and Sellke obtains ratio $d$ in every normed space, which is tight for the $\ell^{\infty}$ norm, and ratio $O(\sqrt{d\log T})$ in Euclidean space, nearly matching $\sqrt{d}$ when $T$ is subexponential in $d$. The gap between $\sqrt{d}$ and $\min\{d, O(\sqrt{d\log T})\}$ remains in these refereed sources. A 2026 preprint by Christianson claims an $\Omega(d)$ lower bound on the competitive ratio of convex body chasing in $\mathbb{R}^d$ for every norm, including the Euclidean norm, which would answer the question negatively; as of 2026-12-12 it is unrefereed in the version cited.

## Sources

- J. Friedman and N. Linial, "On convex body chasing", Discrete and Computational Geometry 9 (1993) 293–321, [doi:10.1007/BF02189324](https://doi.org/10.1007/BF02189324).
- C. J. Argue, A. Gupta, G. Guruganesh and Z. Tang, "Chasing convex bodies with linear competitive ratio", Proceedings of the 31st ACM-SIAM Symposium on Discrete Algorithms (2020); [arXiv:1905.11877v1](https://arxiv.org/abs/1905.11877v1).
- M. Sellke, "Chasing convex bodies optimally", Proceedings of the 31st ACM-SIAM Symposium on Discrete Algorithms (2020); [arXiv:1905.11968v3](https://arxiv.org/abs/1905.11968v3).
- N. Christianson, "A Linear Lower Bound for Convex Body Chasing in Every Norm", [arXiv:2610.32670v2](https://arxiv.org/abs/2610.32670v2) (2026), unrefereed preprint.
