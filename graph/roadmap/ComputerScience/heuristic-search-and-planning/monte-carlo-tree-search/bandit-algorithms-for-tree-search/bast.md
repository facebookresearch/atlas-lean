# BAST, the bandit algorithm for smooth trees

Let $D \ge 1$ and $0 < \beta < 1$, let $N = 2^{D+1} - 1$, let $\delta_0, \delta_1, \dots, \delta_{D-1}$ be positive
reals, the smoothness coefficients, and for $n \ge 1$ let

$$
c_n = \sqrt{\frac{\log\big(2N\, n(n+1)/\beta\big)}{2n}}.
$$

BAST is the [bandit tree search](bandit-tree-search.md) on the binary tree of depth $D$ whose bound of a leaf $i$
visited $n_i \ge 1$ times is $B_i = X_{i,n_i} + c_{n_i}$, and whose bound of a node $i$ of depth $d < D$ visited
$n_i \ge 1$ times, with children $i_1$ and $i_2$, is

$$
B_i = \min\big\{\max(B_{i_1}, B_{i_2}),\ X_{i,n_i} + \delta_d + c_{n_i}\big\}.
$$

## Depends on

- [Bandit tree search on a binary tree](bandit-tree-search.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Coquelin and Munos design the second term of the bound for trees in
which the values of the leaves below a node of depth $d$ differ from the node's value by at most $\delta_d$; it then
caps the bound of that node and cuts off sub-optimal branches without visiting all their leaves (Section 5, p. 6).
They give as typical coefficients $\delta_d = \delta \gamma^d$ with $\gamma < 1$, polynomial ones, and $\delta(D - d)$,
and note that $\delta = 0$ gives UCT with another confidence term, and $\delta = \infty$ a UCB algorithm on the leaves,
which is Flat UCB with BAST's confidence term in place of its own (Section 5, pp. 6–7).

## Sources

- P.-A. Coquelin and R. Munos, "Bandit algorithms for tree search", in *Proceedings of the 23rd Conference on Uncertainty in Artificial Intelligence (UAI 2007)*, Vancouver, 2007; the version read is the HAL deposit, cited by the pages of its PDF file, whose first page is HAL's cover, <https://inria.hal.science/inria-00150207v1>: Section 5, the bound (7) and its confidence term (p. 6), and Remark 1 (p. 7). The source takes $\beta > 0$; the page takes $\beta < 1$, the range in which its results say something.
- P.-A. Coquelin and R. Munos, *Bandit algorithms for tree search*, INRIA research report RR-6141, 2007, cited by its printed pages, <https://inria.hal.science/inria-00136198v2>, also arXiv:cs/0703062: Section 5, the bound (8) (p. 12), with $\sqrt{2 \log(N n(n+1)/\beta)/n}$ in place of the conference version's term.
