# Minimax regret of adversarial bandit convex optimization in dimension d

What is the minimax regret, as a function of the dimension $d$ and the horizon $n$, for adversarial bandit convex optimization with $[0,1]$-valued convex losses on a convex body in $\mathbb{R}^d$? It grows as $\sqrt{n}$ up to factors polynomial in $d$, but the correct power of $d$ is open.

Let $K \subset \mathbb{R}^d$ be a convex body. In each round $t = 1, \dots, n$, a nonanticipating adversary chooses a convex function $f_t : K \to [0, 1]$ as a function of the learner's past actions $A_1, \dots, A_{t-1}$ (but not of $A_t$ or the learner's internal randomness in round $t$); the learner then chooses $A_t \in K$ and observes only the value $f_t(A_t)$. The regret is

$$
R_n = \sum_{t=1}^{n} f_t(A_t) - \inf_{x \in K} \sum_{t=1}^{n} f_t(x),
$$

and the minimax regret $R^{*}(n, d)$ is the infimum over learners of the supremum, over convex bodies $K \subset \mathbb{R}^d$ and adversaries, of $\mathbb{E}[R_n]$; the infimum is used because a convex function on $K$ need not attain its minimum when it is not lower semicontinuous. Since $R_n \le n$ always, rates of the form $d^{\gamma}\sqrt{n}$ are meaningful only for large horizons. The question is to determine the exponent $\gamma$ for which, for some constant $C$ and all $d \ge 1$ and $n \ge d^{C}$,

$$
R^{*}(n, d) = \tilde\Theta\big(d^{\gamma} \sqrt{n}\big),
$$

where $\tilde\Theta$ hides factors polylogarithmic in $n$ and $d$, and in particular whether $\gamma = 3/2$.

## What would settle it

An algorithm with regret $\tilde O(d^{\gamma}\sqrt{n})$ together with a matching lower bound $\Omega(d^{\gamma}\sqrt{n})$, both for every $d$ and all $n \ge d^{C}$, would settle the question.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Linear losses already force regret $\Omega(d\sqrt{n})$. Bubeck, Eldan and Lee give a polynomial-time algorithm with regret $\tilde O(\mathrm{poly}(d)\sqrt{n})$, and Lattimore shows, non-constructively, that the minimax regret is $\tilde O(d^{5/2}\sqrt{n})$. A 2026 preprint by Bakhtiari, Jamieson, Lattimore and Ratliff claims an algorithm with regret $\tilde O(d^{3/2}\sqrt{n})$, matching a rate conjectured by Bubeck et al., and cites a lower bound of $\Omega(d^{4/3}\sqrt{n})$ attributed to Rajaraman and Han; these are unrefereed claims, and if both hold the remaining gap is a factor $d^{1/6}$. The full-information analogue is the [online convex optimization protocol](../../online-learning-and-boosting/online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md), where regret $O(\sqrt{n})$ is achievable with dimension-free constants for bounded gradients.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../../online-learning-and-boosting/online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)

## Proof depends on

None.

## Sources

- T. Lattimore, "Improved Regret for Zeroth-Order Adversarial Bandit Convex Optimisation", Mathematical Statistics and Learning (2020), arXiv:2006.00475v2.
- S. Bubeck, R. Eldan, Y. T. Lee, "Kernel-based methods for bandit convex optimization", STOC 2017; Journal of the ACM 68(4) (2021).
- V. Dani, T. P. Hayes, S. M. Kakade, "The Price of Bandit Information for Online Optimization", NeurIPS 2007.
- A. Bakhtiari, K. Jamieson, T. Lattimore, L. Ratliff, "Adversarial Bandit Convex Optimization with d^{3/2} sqrt(n) Regret", [arXiv preprint](https://arxiv.org/abs/2611.33531) (unrefereed).
