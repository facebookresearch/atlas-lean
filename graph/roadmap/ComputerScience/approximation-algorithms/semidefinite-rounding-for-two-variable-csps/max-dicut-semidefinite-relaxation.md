# The objective of the MAX-DICUT semidefinite relaxation

Let $V$ be a finite set of vertices, possibly empty, with a real weight $w_{ij} \ge 0$ on each ordered pair $(i, j) \in V \times V$: the weights $w_{ij}$ and $w_{ji}$ are independent, loops $(i, i)$ carry weights too, and a weight $0$ stands for an absent arc. Index vectors by the vertices and one further reference index $0 \notin V$. For a real inner product space $E$ of any dimension and any family of vectors $v_0$ and $v_i$ ($i \in V$) in $E$, not necessarily of norm $1$, the *objective of the MAX-DICUT relaxation* (P″) of Goemans and Williamson is

$$
\sum_{i \in V} \sum_{j \in V} \frac{w_{ij}}{4} \bigl(1 + \langle v_0, v_i \rangle - \langle v_0, v_j \rangle - \langle v_i, v_j \rangle\bigr),
$$

the sum running over all ordered pairs of vertices, loops included; it is $0$ when $V$ is empty.

## Remarks

The source's claims beyond the statement above. "The maximum directed cut problem is that of finding the set of vertices $S$ that maximizes the weight of the edges with their tails in $S$ and their heads in $\bar{S}$" (Section 7.3, p. 1138). With "a variable $y_0$ that will denote the $S$ side of the cut. Thus, $i \in S$ iff $y_i = y_0$. Then arc $(i, j)$ contributes weight $\frac{1}{4} w_{ij}(1 + y_i y_0)(1 - y_j y_0) = \frac{1}{4} w_{ij}(1 + y_i y_0 - y_j y_0 - y_i y_j)$ to the cut" (p. 1138): see [Sdp Objective sign eq cut Weight](sdp-objective-sign-eq-cut-weight.md) and [Arc Score sign eq one iff](arc-score-sign-eq-one-iff.md). (P″) is taken "subject to: $v_i \in S_n$" (p. 1138): see [Is Relaxation Solution](is-relaxation-solution.md). "As we will show, the performance guarantee $\beta$ is slightly weaker, namely"

$$
\beta = \min_{0 \le \theta < \arccos(-1/3)} \frac{2}{\pi}\,\frac{2\pi - 3\theta}{1 + 3\cos\theta} > 0.79607
$$

(p. 1138): see [Is Least beta and lt](is-least-beta-and-lt.md). Lemma 7.3.2, "For any $v_i, v_j, v_k \in S_n$" (p. 1139): see [Beta mul arc Score le](beta-mul-arc-score-le.md).

## Sources

- M. X. Goemans and D. P. Williamson, "Improved Approximation Algorithms for Maximum Cut and Satisfiability Problems Using Semidefinite Programming", Journal of the ACM 42(6), 1995, pp. 1115–1145, doi:[10.1145/227683.227684](https://doi.org/10.1145/227683.227684), Section 7.3, p. 1138 (the weight an arc contributes to the cut, the relaxation (P″) of program (Q″), and the constant $\beta$), and Lemma 7.3.2, p. 1139; journal pages read in the copy at <https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf>.
