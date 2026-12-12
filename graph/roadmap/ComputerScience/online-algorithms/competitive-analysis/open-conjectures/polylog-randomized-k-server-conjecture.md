# Randomized k-server with competitive ratio polylogarithmic in k

Is there a constant $c$ such that every metric space with more than $k$ points admits a randomized online $k$-server algorithm that is $O(\log^{c} k)$-competitive, with the ratio independent of the size and aspect ratio of the metric? The original $O(\log k)$ conjecture is false, and current general bounds depend on the metric's size.

**Problem.** The $k$-server problem is as in [The k-server problem](../../paging-and-k-server/the-k-server-problem.md). A randomized online algorithm is $\rho$-competitive against oblivious adversaries on $(M,d)$ if for every initial configuration $C_0$ there is a constant $b$ such that for every finite request sequence $\sigma$, fixed in advance of the algorithm's random choices,

$$
\mathbb{E}[\mathrm{ALG}(\sigma)] \le \rho \cdot \mathrm{OPT}(\sigma) + b.
$$

**Question.** Are there constants $c \ge 1$ and $C$ such that for every $k \ge 2$ and every finite metric space $(M,d)$ with $|M| \ge k+1$ there is a randomized online algorithm that is $C\log^{c} k$-competitive against oblivious adversaries on $(M,d)$? Any such $c$ must satisfy $c \ge 2$ by the known lower bound. A ratio depending on $k$ alone is already achieved by the deterministic $(2k-1)$-competitive work function algorithm, so the open part is a polylogarithmic dependence on $k$ alone.

## Depends on

- [The k-server problem](../../paging-and-k-server/the-k-server-problem.md)

## Proof depends on

None.

## What would settle it

- A positive answer: an algorithm with a proof that its ratio is $O(\log^{c} k)$ on every metric with no dependence on $|M|$ or on the aspect ratio, for instance through embeddings into hierarchically separated trees whose distortion depends only on $k$.
- A negative answer: metrics on which every randomized algorithm has ratio $\omega(\log^{c} k)$ for every fixed $c$, for example a ratio growing like a power of $k$ or depending on $|M|$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Bansal, Buchbinder, Mądry and Naor gave the first polylogarithmic bound depending on $n = |M|$, and Bubeck, Cohen, Lee, Lee and Mądry obtain $O(\log^2 k)$ on hierarchically separated trees ([Randomized $O(\log^2 k)$-competitive k-server on HSTs](../../randomized-k-server-by-mirror-descent/k-server-on-hst-log-squared.md)), hence $O(\log^2 k\log n)$ and $O(\log^3 k\log\Delta)$ on general metrics with aspect ratio $\Delta$ ([Polylogarithmic randomized k-server on general metrics](../../randomized-k-server-by-mirror-descent/k-server-general-metrics-polylog.md)). Bubeck, Coester and Rabani construct $(k+1)$-point metrics forcing ratio $\Omega(\log^2 k)$ ([Some $(k+1)$-point metrics force $\Omega(\log^2 k)$ randomized k-server ratio](../../randomized-k-server-lower-bounds/k-server-log-squared-lower-bound.md)), which refutes the $O(\log k)$ conjecture ([The randomized k-server conjecture is false](../../randomized-k-server-lower-bounds/randomized-k-server-conjecture-false.md)) and leaves open a ratio depending on $k$ alone. Without a dependence on $n$ or $\Delta$, the best general bound in these sources is the deterministic $2k-1$.

## Sources

- N. Bansal, N. Buchbinder, A. Mądry and J. Naor, "A polylogarithmic-competitive algorithm for the k-server problem", Journal of the ACM 62(5) (2015), [doi:10.1145/2783434](https://doi.org/10.1145/2783434).
- S. Bubeck, M. B. Cohen, J. R. Lee, Y. T. Lee and A. Mądry, "k-server via multiscale entropic regularization", Proceedings of the 50th ACM Symposium on Theory of Computing (2018); [arXiv:1711.01085v1](https://arxiv.org/abs/1711.01085v1).
- S. Bubeck, C. Coester and Y. Rabani, "The randomized k-server conjecture is false!", Proceedings of the 55th ACM Symposium on Theory of Computing (2023); [arXiv:2211.05753v2](https://arxiv.org/abs/2211.05753v2), Section 1.
- E. Koutsoupias, "The k-server problem", Computer Science Review 3(2) (2009) 105–118.
